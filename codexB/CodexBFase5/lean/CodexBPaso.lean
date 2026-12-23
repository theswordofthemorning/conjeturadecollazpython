import CodexBCapas

/- Codex B · Comparación entre dos marcas sucesivas. El entero v es
   la entrada óptima de la fase siguiente antes de quitar los factores 2. -/
namespace CodexBPaso
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo CodexBCapas
variable {x y z a b d i j h k v e u : ℕ}

/-- La ventaja al pasar de d a d+1 en el destino T^(d+1) a
    se calcula en una ventana de una unidad tras retirar el peso común. -/
theorem encierra (o : a%2=1) (g : Optimo a)
    (r : CodexBFijo.Gana (T a) d v) :
    3^peso d (T a)*(3*a) < 2*(3^peso d v*v) ∧
    2*(3^peso d v*v) ≤ 3^peso d (T a)*(3*a+1) := by
  have t : CodexBFijo.Gana a (d+1) a := ⟨rfl,g _⟩
  have s := (salto t).mpr o
  unfold Salto at s
  rw [←g,iterar,←r.2] at s
  have f := separa d a
  rw [o,mul_one] at f
  have c := menor d (T a)
  rw [←r.2] at c
  have p : bruto (d+1) a = 3^peso d (T a)*(3*a) := by
    rw [bruto,peso,o,pow_add,pow_one]
    ring
  rw [p] at s f
  exact ⟨s,by change 2*bruto d v ≤ _;linarith only [f,c]⟩

theorem orden {p q : ℕ}
    (f : 3^p*(3*a)<2*(3^q*v)) (g : 2*(3^q*v) ≤ 3^p*(3*a+1)) :
    q≤p := by
  by_contra! h
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show p+1≤q by omega)
  rw [eq,pow_add,pow_succ] at f g
  have b : 3*a < 6*3^k*v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^p)
    linarith only [f]
  have s : 6*3^k*v ≤ 3*a+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^p by positivity)
    linarith only [g]
  rw [mul_assoc 6] at b s
  omega

def Ventana (a v e : ℕ) : Prop :=
  3^e*(3*a)<2*v ∧ 2*v≤3^e*(3*a+1)

theorem ventana (o : a%2=1) (g : Optimo a)
    (r : CodexBFijo.Gana (T a) d v) :
    ∃ e, peso d (T a)=peso d v+e ∧ Ventana a v e := by
  obtain ⟨f,t⟩ := encierra o g r
  obtain ⟨e,u⟩ := Nat.exists_eq_add_of_le (orden f t)
  rw [u,pow_add] at f t
  refine ⟨e,u,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^peso d v)
    linarith only [f]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^peso d v by positivity)
    linarith only [t]

theorem exacto (o : a%2=1) (w : Ventana a v e) :
    T a ≤ v ∧ (e=0 ↔ T a=v) := by
  have p := primer a
  rw [o,pow_one] at p
  have f := w.1
  have h := Nat.le_mul_of_pos_left (3*a) (show 0<3^e by positivity)
  refine ⟨by omega, ?_,?_⟩
  · intro t
    have b := w.2
    rw [t,pow_zero,one_mul] at b
    omega
  · intro t
    by_contra! g
    have b : 3≤3^e := Nat.pow_le_pow_right (n:=3) (i:=1) (j:=e) (by decide) (by omega)
    have s := Nat.mul_le_mul_right (3*a) b
    omega

theorem quitar_pares (k b : ℕ) :
    iterar k (2^k*b)=b ∧ peso k (2^k*b)=0 := by
  induction k with
  | zero => simp [iterar,peso]
  | succ k ih =>
    rw [pow_succ',mul_assoc,iterar,peso,show 2*(2^k*b)%2=0 by omega,
        show T (2*(2^k*b))=2^k*b by simp [T],zero_add]
    exact ih

theorem no_atajo (o : a%2=1) (w : Ventana a (2^k*b) e)
    (hk : k≤d) (s : peso d (T a)=peso d (2^k*b)+e) :
    iterar (k+1) a=b ↔ e=0 := by
  obtain ⟨i,p⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨z,t⟩ := quitar_pares k b
  constructor
  · intro eq
    rw [iterar] at eq
    rw [p,sumaPeso,sumaPeso,eq,z,t] at s
    have f : peso k (T a)=e := by omega
    by_contra! pos
    have h := CitasProporcionales.estricto (show 0<peso k (T a) by omega)
    rw [f,eq] at h
    have u := primer a
    rw [o,pow_one] at u
    have r := w.2
    rw [u] at r
    linarith only [h,r]
  · intro p
    rw [iterar,(exacto o w).2.mp p,z]

/-- La V que enlaza dos marcas viene con el reloj común d y la
    diferencia de pesos e. Se puede exigir cualquier distancia mínima H
    para el reloj observado, sin cambiar a ni b. -/
theorem enlace (o : a%2=1) (g : Optimo a) (r : Representa (T a) (2^k*b))
    (i : b%2=1) :
    ∃ e D, Ventana a (2^k*b) e ∧ (iterar (k+1) a=b ↔ e=0) ∧
      (∀ d≥D, iterar (d+(k+1)) a=iterar d b ∧
        peso (d+(k+1)) a=peso d b+(e+1)) ∧
      (∀ j<k, ¬ Marca (iterar (j+1) a)) ∧ Marca (iterar (k+1) a) := by
  obtain ⟨L,t⟩ := tardio r
  obtain ⟨e,p,w⟩ := ventana o g (t (k+L) (by omega))
  have a1 := no_atajo o w (by omega) p
  obtain ⟨_,m,n⟩ := longitud r i
  refine ⟨e,L,w,a1,?_,fun j hj => n j hj,m⟩
  have f := (t (k+L) (by omega)).1
  obtain ⟨b1,b2⟩ := quitar_pares k b
  intro d hd
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show L+u+(k+1)=k+L+u+1 by omega,iterar,peso,o,Salidas.sumar (k+L) u,
      sumaPeso (k+L) u,←f,p]
  rw [Salidas.sumar k L,sumaPeso k L,b1,b2,Salidas.sumar L u,sumaPeso L u]
  exact ⟨rfl,by omega⟩

theorem siguiente (o : a%2=1) (g : Optimo a) :
    ∃ k b e, b%2=1 ∧ Optimo b ∧ Representa (T a) (2^k*b) ∧
      Ventana a (2^k*b) e ∧ (iterar (k+1) a=b ↔ e=0) ∧
      (∀ j<k, ¬ Marca (iterar (j+1) a)) ∧ Marca (iterar (k+1) a) := by
  obtain ⟨v,f,r⟩ := representante (BasesPadres.positivo 1 a (by omega) : 0<T a)
  obtain ⟨k,b,t,_,i,u⟩ := quitar f r.2
  rw [t] at r
  obtain ⟨e,_,w,s,_,n,m⟩ := enlace o g r i
  exact ⟨k,b,e,i,u,r,w,s,n,m⟩

end CodexBPaso

#print axioms CodexBPaso.encierra
#print axioms CodexBPaso.ventana
#print axioms CodexBPaso.no_atajo
#print axioms CodexBPaso.enlace
#print axioms CodexBPaso.siguiente
