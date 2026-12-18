/- El reloj se inicia en X(t)=T^16 n(t). El número de enlaces es libre.
   La prueba no presupone que todos los parámetros estén conectados. -/
import IdentidadBase
namespace RedBase
open Salidas IgualdadIdentitaria IdentidadBase QuinceMenos

def Unidad (y : Nat) : Prop := y%3 ≠ 0
def Visita (h t y : Nat) : Prop := ∃ j, j≤h ∧ iterar j (X t) = y
def Cubre (h : Nat) : Prop := ∀ y, Unidad y → ∃ t, Visita h t y
def Arista (L a b : Nat) : Prop :=
  ∃ i j, i≤L ∧ j≤L ∧ iterar i (X a) = iterar j (X b)
inductive Cadena (L : Nat) : Nat → Nat → Prop where
  | refl (a) : Cadena L a a
  | une {a b} : Arista L a b → Cadena L a b
  | sim {a b} : Cadena L a b → Cadena L b a
  | trans {a b c} : Cadena L a b → Cadena L b c → Cadena L a c

theorem centro (t : Nat) : Identicos (n t) (X t) := by
  rw [← entrada]
  exact adelante 16 _

theorem sana {L a b : Nat} (p : Cadena L a b) : Identicos (n a) (n b) := by
  induction p with
  | refl a => exact identicos_refl _
  | sim _ ih => exact identicos_symm ih
  | trans _ _ u v => exact identicos_trans u v
  | @une a b h =>
    obtain ⟨i,j,_,_,e⟩ := h
    exact identicos_trans (centro a) (identicos_trans
      (encuentro (i:=i) (j:=j) e) (identicos_symm (centro b)))

theorem sigue {y : Nat} (e : Unidad y) : Unidad (paso y) := by
  unfold Unidad at *
  unfold IgualdadIdentitaria.paso
  split <;> omega

theorem enlace {h a b y : Nat} (u : Visita h a y) (v : Visita h b (paso y)) :
    Arista (h+1) a b := by
  obtain ⟨i,hi,ei⟩ := u
  obtain ⟨j,hj,ej⟩ := v
  rcases Nat.mod_two_eq_zero_or_one y with p|p
  · refine ⟨i+1,j,by omega,by omega,?_⟩
    rw [sumar,ei,ej,paso_par p,iterar,iterar]
    unfold T
    simp [p]
  · refine ⟨i+1,j+1,by omega,by omega,?_⟩
    rw [sumar,sumar j,ei,ej,paso_impar p,iterar,iterar,iterar,iterar]
    unfold T
    split <;> split <;> omega

theorem rastro {h : Nat} (c : Cubre h) (t k : Nat) :
    ∃ u, Cadena (h+1) t u ∧ Visita h u (camino k (X t)) ∧ Unidad (camino k (X t)) := by
  induction k with
  | zero =>
    refine ⟨t, Cadena.refl _, ⟨0,Nat.zero_le _,rfl⟩,?_⟩
    change X t % 3 ≠ 0
    unfold X
    omega
  | succ k ih =>
    obtain ⟨a,p,v,e⟩ := ih
    obtain ⟨b,q⟩ := c _ (sigue e)
    exact ⟨b,Cadena.trans p (Cadena.une (enlace v q)),q,sigue e⟩

theorem exacta {h : Nat} (c : Cubre h) (a b : Nat) :
    Cadena (h+1) a b ↔ Identicos (n a) (n b) := by
  refine ⟨sana,?_⟩
  intro g
  obtain ⟨i,j,k⟩ := identicos_trans (identicos_symm (centro a))
    (identicos_trans g (centro b))
  obtain ⟨u,p,⟨r,hr,x⟩,_⟩ := rastro c a i
  obtain ⟨v,q,⟨s,hs,y⟩,_⟩ := rastro c b j
  have ar : Arista (h+1) u v := ⟨r,s,by omega,by omega,by rw [x,y,k]⟩
  exact Cadena.trans (Cadena.trans p (Cadena.une ar)) (Cadena.sim q)

theorem criterio {h : Nat} (c : Cubre h) :
    (∀ a, Cadena (h+1) a 0) ↔ Collatz := by
  rw [← objetivo]
  exact forall_congr' (fun a => exacta c a 0)

theorem potencias : Cubre 1062881 := by
  intro y u
  obtain ⟨t,j,k,e⟩ := representante u
  rw [sumar,entrada] at e
  exact ⟨t,j,by omega,e⟩

theorem sin_hipotesis : (∀ a, Cadena 1062882 a 0) ↔ Collatz :=
  criterio potencias


/- Si ningún segmento toca y antes de L, una visita ulterior a y es
   una propiedad invariante en las componentes del grafo de plazo L. -/
def Pasa (y t : Nat) := ∃ k, iterar k (X t) = y

theorem conserva_paso {L y a b : Nat}
    (larga : ∀ t k, iterar k (X t) = y → L ≤ k)
    (a_b : Arista L a b) (e : Pasa y a) : Pasa y b := by
  obtain ⟨i,j,li,_,f⟩ := a_b
  obtain ⟨k,h⟩ := e
  have l := larga a k h
  have lk : i+(k-i)=k := by omega
  exact ⟨j+(k-i), by rw [sumar,←f,←sumar,lk,h]⟩

theorem conserva {L y a b : Nat}
    (larga : ∀ t k, iterar k (X t) = y → L ≤ k)
    (p : Cadena L a b) : Pasa y a ↔ Pasa y b := by
  induction p with
  | refl => exact Iff.rfl
  | sim _ e => exact e.symm
  | trans _ _ u v => exact u.trans v
  | une h =>
    refine ⟨conserva_paso larga h,conserva_paso larga ?_⟩
    obtain ⟨i,j,u,v,e⟩ := h
    exact ⟨j,i,v,u,e.symm⟩

/- Verificar la cadena completa mediante los dos relojes de cada enlace. -/
def correcto (L : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | t, [] => t == 0
  | t, (i,u,j)::cola =>
    decide (i≤L) && decide (j≤L) && iterar i (X t) == iterar j (X u) &&
      correcto L u cola

theorem enlaza {L : Nat} {lista : List (Nat × Nat × Nat)} {t : Nat}
    (e : correcto L t lista = true) : Cadena L t 0 := by
  induction lista generalizing t with
  | nil =>
    have a : t = 0 := by simpa [correcto] using e
    rw [a]
    exact Cadena.refl _
  | cons z cola ih =>
    obtain ⟨i,u,j⟩ := z
    simp only [correcto,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    obtain ⟨⟨⟨p,q⟩,h⟩,l⟩ := e
    exact Cadena.trans (Cadena.une ⟨i,j,p,q,h⟩) (ih l)

def ejemplo := 85838097159831338724
def sitio := 756994904050345
def lista : List (Nat × Nat × Nat) :=
  [(59,477416784893166101,42),
   (59,21242482677436437,45),
   (59,83717580428735953273,44),
   (59,1277428900584960,43),
   (59,20717715220818285,44),
   (59,1382740575803537,44),
   (59,32080207937,23),
   (59,31607385880577,42),
   (59,768926731557719,43),
   (59,316788051641,43),
   (59,14095366805,45),
   (59,132293274,38),
   (59,2616151,47),
   (59,254577111,45),
   (59,57344545,41),
   (59,620022311,45),
   (59,191607,41),
   (59,253,32),
   (58,0,58)]

set_option maxHeartbeats 900000 in
theorem alcanza : Cadena 59 ejemplo 0 :=
  enlaza (lista:=lista) (by decide +kernel)

def bajo (y : Nat) : Nat → Nat → Bool
  | 0,z => decide (z < y)
  | h+1,z => decide (z < y) && bajo y h (T z)

theorem bajo_sirve {h y z : Nat} (b : bajo y h z = true) (k : Nat) (l : k≤h) :
    iterar k z < y := by
  induction h generalizing k z with
  | zero =>
    have : k=0 := by omega
    subst k
    simpa [iterar,bajo] using b
  | succ h ih =>
    simp only [bajo,Bool.and_eq_true,decide_eq_true_eq] at b
    cases k with
    | zero => exact b.1
    | succ k => exact ih b.2 k (by omega)

theorem ciclo (k : Nat) : iterar k 1=1 ∨ iterar k 1=2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [sumar]
    rcases ih with h|h <;> rw [h] <;> decide

theorem evita : ¬Pasa sitio 0 := by
  rintro ⟨k,h⟩
  by_cases l : k ≤ 116
  · have e := bajo_sirve (h:=116) (y:=sitio) (z:=X 0) (by decide +kernel) k l
    rw [h] at e
    exact Nat.lt_irrefl _ e
  · rw [show k = 116+(k-116) by omega,sumar,show iterar 116 (X 0)=1 by decide +kernel] at h
    have u := ciclo (k-116)
    unfold sitio at h
    omega

theorem borde (larga : ∀ t k, iterar k (X t) = sitio → 58 ≤ k) :
    ¬Cadena 58 ejemplo 0 := by
  intro p
  exact evita ((conserva larga p).mp ⟨58,by decide +kernel⟩)

#print axioms sana
#print axioms exacta
#print axioms criterio
#print axioms sin_hipotesis
#print axioms alcanza
#print axioms evita
#print axioms borde
end RedBase
