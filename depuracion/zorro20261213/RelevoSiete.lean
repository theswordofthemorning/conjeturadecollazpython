/- Dos índices distintos de la fila 19 con las mismas dos clases de encuentro. -/
import AnterioresSiete
import VecinasLazo

namespace RelevoSiete
open Salidas TresUnos

theorem izquierda (v : Nat) :
    iterar 6 (9*(64*v+2)+7)=iterar 1 (9*(18*v)+7) ∧
    peso 6 (9*(64*v+2)+7)=3 := by
  simp only [iterar, peso]
  rw [paso (864*v+38) (x:=9*(64*v+2)+7) (by omega),
      paso (432*v+19) (x:=864*v+38) (by omega),
      paso (648*v+29) (x:=432*v+19) (by omega),
      paso (972*v+44) (x:=648*v+29) (by omega),
      paso (486*v+22) (x:=972*v+44) (by omega),
      paso (243*v+11) (x:=486*v+22) (by omega),
      paso (243*v+11) (x:=9*(18*v)+7) (by omega)]
  omega

theorem derecha (v : Nat) :
    iterar 5 (81*(64*v+2)+64)=81*(18*v)+64 ∧
    peso 5 (81*(64*v+2)+64)=2 := by
  simp only [iterar, peso]
  rw [paso (2592*v+113) (x:=81*(64*v+2)+64) (by omega),
      paso (3888*v+170) (x:=2592*v+113) (by omega),
      paso (1944*v+85) (x:=3888*v+170) (by omega),
      paso (2916*v+128) (x:=1944*v+85) (by omega),
      paso (1458*v+64) (x:=2916*v+128) (by omega)]
  omega

def Lista (q m : Nat) : Prop :=
  (q=1 ∧ m=1) ∨ (q=3 ∧ m=2) ∨ (q=9 ∧ (m=3 ∨ m=4)) ∨
  (q=27 ∧ (m=6 ∨ m=8)) ∨ (q=81 ∧ (m=11 ∨ m=12 ∨ m=16)) ∨
  (q=243 ∧ 1≤m ∧ 2*m≤q) ∨ (729≤q ∧ 1≤m ∧ 2*m≤q)

theorem doble {q m : Nat} (f : Lista q m) : Lista (3*q) (2*m) := by
  rcases f with h|h|h|h|h|h|h
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega
  · right; right; right; right; right; right; omega

theorem impar {q m : Nat} (f : Lista q m) (h : 3 ∣ 2*m+1) :
    Lista q ((2*m+1)/3) := by
  rcases f with h'|h'|h'|h'|h'|h'|h'
  · left; omega
  · omega
  · right; right; left; omega
  · omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

theorem forma {i a v : Nat} (h : iterar i a+1=3^i*v) :
    ∃ e m, peso i a+e=i ∧ Lista (3^e) m ∧ a+m=3^e*(2^i*v) := by
  induction i generalizing a v with
  | zero =>
    simp only [iterar, Nat.pow_zero, Nat.one_mul] at h
    exact ⟨0,1,rfl,Or.inl ⟨rfl,rfl⟩,by simp [h]⟩
  | succ i ih =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc] at h
    obtain ⟨w,m,c,f,e⟩ := ih h
    rw [Nat.mul_left_comm (2^i),Nat.mul_left_comm (3^w)] at e
    rw [Nat.pow_succ' (m:=2),Nat.mul_assoc,peso]
    unfold T at e
    split at e
    · refine ⟨w+1,2*m,by omega,?_,?_⟩
      · rw [Nat.pow_succ']; exact doble f
      · rw [Nat.pow_succ',Nat.mul_assoc, Nat.mul_left_comm (3^w)]; omega
    · refine ⟨w,(2*m+1)/3,by omega,?_,?_⟩
      · exact impar f (by omega)
      · rw [Nat.mul_left_comm (3^w)]; omega

def posible (x : Nat) : Bool :=
  x==7 || x==22 || x==68 || x==69 || x==208 || x==210 ||
  x==632 || x==636 || x==637 || (1823≤x && x≤1943) || 5468≤x

theorem necesario {x q m : Nat} (h : Lista q m) (e : x+m=8*q) : posible x=true := by
  simp only [posible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  unfold Lista at h; omega

def revisar : Nat → Nat → Bool
  | 0, b => b==1
  | d+1,b => !posible b && revisar d (T b)

theorem revisado {b l : Nat} (h : revisar l b=true) (d : Nat) :
    posible (iterar d b)=false := by
  induction l generalizing b d with
  | zero =>
    simp [revisar] at h
    subst b
    have := VisitaSiete.bajo (b:=1) (by unfold VisitaSiete.Bajo; omega) d
    unfold VisitaSiete.Bajo at this
    cases h1 : posible (iterar d 1) with
    | false => rfl
    | true =>
      simp only [posible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h1
      omega
  | succ l ih =>
    simp [revisar] at h
    cases d with
    | zero => exact h.1
    | succ d => exact ih h.2 d

theorem tabla : revisar 4 16=true ∧ revisar 6 64=true ∧
    revisar 74 145=true ∧ revisar 11 226=true ∧ revisar 10 11=true := by decide +kernel

#print axioms izquierda
#print axioms derecha
#print axioms forma
#print axioms necesario
#print axioms revisado
#print axioms tabla

def Extremo (t a : Nat) : Prop :=
  (a%9=7 ∧ a≤32*t+25) ∨ (a%81=64 ∧ a≤288*t+226)

theorem corto {t a j d v : Nat} (ha : Extremo t a) (e : 9*t+7+1=2^(j+(d+1))*v)
    (h : iterar j a=iterar (j+(d+1)) (9*t+7)) : False := by
  have z : iterar j a+1=3^j*(3^(d+1)*v) := by
    rw [h,Triangulo.racha _ _ _ e,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨l,m,_,f,r⟩ := forma z
  let b := 2^j*(3^(d+1)*v)
  change a+m=3^l*b at r
  have p : 3*(9*t+8)≤2*b := by
    rw [Nat.pow_add,Nat.pow_succ' (n:=d),Nat.mul_assoc,Nat.mul_assoc 2,
        Nat.mul_left_comm (2^j)] at e
    have := Nat.mul_le_mul_left (2^j) (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_left (by decide : 2≤3) d))
    unfold b
    rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm (2^j)]
    omega
  have db : 3 ∣ b := by
    unfold b
    rw [Nat.pow_succ', Nat.mul_assoc 3, Nat.mul_left_comm (2^j)]
    exact ⟨_,rfl⟩
  obtain ⟨a',da⟩ := db
  unfold Extremo at ha
  by_cases big : 27≤3^l
  · have := Nat.mul_le_mul_right (b-1) big
    rw [Nat.mul_sub (3^l),Nat.mul_one] at this
    unfold Lista at f
    omega
  · rcases (show 3^l=1 ∨ 3^l=3 ∨ 3^l=9 by unfold Lista at f; omega) with k|k|k <;>
      rw [k] at r f <;> unfold Lista at f <;> omega

theorem centros {d b : Nat} (hb : b=7 ∨ b=16 ∨ b=25 ∨ b=64 ∨ b=145 ∨ b=226)
    (h : posible (iterar d b)=true) : (b=7 ∧ d=0) ∨ (b=25 ∧ d=5) := by
  obtain ⟨h16,h64,h145,h226,h11⟩ := tabla
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · cases d with
    | zero => exact .inl ⟨rfl,rfl⟩
    | succ d => change posible (iterar d 11)=true at h; rw [revisado h11] at h; contradiction
  · rw [revisado h16] at h; contradiction
  · match d with
    | 0 | 1 | 2 | 3 | 4 => contradiction
    | 5 => exact .inr ⟨rfl,rfl⟩
    | d+6 => change posible (iterar d 11)=true at h; rw [revisado h11] at h; contradiction
  · rw [revisado h64] at h; contradiction
  · rw [revisado h145] at h; contradiction
  · rw [revisado h226] at h; contradiction

def Contacto (t i j a : Nat) : Prop :=
  (a=9*t+7 ∧ j=i ∧ peso j a=i) ∨ (a=32*t+25 ∧ j=i+5 ∧ 0<i ∧ peso j a=i+2)

theorem largo {t a i d v r : Nat} (ini : Extremo t a) (ht : 3^(r+4) ∣ t)
    (e : 9*t+7+1=2^i*v) (h : iterar (d+i) a=iterar i (9*t+7))
    (p : peso (d+i) a≤i+r+2) : Contacto t i (d+i) a := by
  rw [sumar] at h
  rw [EntradaDirecta.sumarPeso] at p
  have z : iterar i (iterar d a)+1=3^i*v := by rw [h,Triangulo.racha _ _ _ e]
  obtain ⟨l,m,c,f,g⟩ := forma z
  rw [← e] at g
  let q := 3^l
  change Lista q m at f
  have dv : 3^(peso d a+4) ∣ q*(9*t) := by
    apply Nat.dvd_trans (Nat.pow_dvd_pow 3 (show peso d a+4≤l+(2+(r+4)) by omega))
    rw [Nat.pow_add, Nat.pow_add 3 2]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ ht)
  obtain ⟨x,dx⟩ := dv
  rw [Nat.pow_add,Nat.mul_assoc] at dx
  let n := 81*x
  change q*(9*t)=3^(peso d a)*n at dx
  change iterar d a+m=q*(9*t+7+1) at g
  rw [show 9*t+7+1=8+9*t by omega,Nat.mul_add,dx,Nat.mul_comm q 8] at g
  have hc : 0<8*q-m := by unfold Lista at f; omega
  obtain ⟨b,_,ha,hb,hw⟩ := VisitaSiete.sombra hc (j:=d) (A:=a) (n:=n) (by omega)
  have rem : a=b+81*(2^d*x) := by
    unfold n at ha
    rw [Nat.mul_left_comm (2^d)] at ha
    exact ha
  have coste (s : Nat) (hs : s≤b+1) : s*(9*t)≤8*(2^d*n) := by
    have bound := EntradaDirecta.techo d b
    rw [hw,hb] at bound
    have cost := Nat.mul_le_mul_right n (Nat.le_trans
      (Nat.mul_le_mul_left (3^(peso d a)) hs)
      (Nat.le_trans bound (Nat.mul_le_mul_left (2^d)
        (show 8*q-m+1≤8*q by unfold Lista at f; omega))))
    rw [Nat.mul_comm _ s,Nat.mul_assoc s,← dx] at cost
    have key : q*(s*(9*t))≤q*(8*(2^d*n)) := by
      rw [Nat.mul_left_comm q s]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cost
    exact Nat.le_of_mul_le_mul_left key (by omega)
  have opciones : b=7 ∨ b=16 ∨ b=25 ∨ b=64 ∨ b=145 ∨ b=226 := by
    rcases ini with hi|hi
    · by_cases big : 34≤b
      · have := coste 35 (by omega); omega
      · omega
    · by_cases big : 307≤b
      · have := coste 308 (by omega); omega
      · omega
  have eq : iterar d b+m=8*q := by omega
  unfold Contacto
  rw [EntradaDirecta.sumarPeso]
  rcases centros opciones (necesario f eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change 7+m=8*q at eq
    have hq : q=1 := by unfold Lista at f; omega
    have hl : l=0 := by
      cases l with
      | zero => rfl
      | succ l => unfold q at hq; rw [Nat.pow_succ'] at hq; omega
    simp only [peso,Nat.pow_zero,Nat.one_mul] at ha dx ⊢
    rw [hq,Nat.one_mul] at dx
    omega
  · change 22+m=8*q at eq
    have hq : q=3 := by unfold Lista at f; omega
    have hl : l=1 := by
      cases l with
      | zero => change 1=3 at hq; omega
      | succ l =>
        cases l with
        | zero => rfl
        | succ l => unfold q at hq; rw [Nat.pow_succ',Nat.pow_succ'] at hq; omega
    change 3=peso 5 a at hw
    rw [hq,← hw] at dx
    change 3*(9*t)=27*n at dx
    change a=25+32*n at ha
    omega

theorem contactos {t a i j r : Nat} (ini : Extremo t a) (ht : 3^(r+4) ∣ t)
    (e : 2^i ∣ 9*t+7+1) (h : iterar j a=iterar i (9*t+7))
    (p : peso j a≤i+r+2) : Contacto t i j a := by
  obtain ⟨v,hv⟩ := e
  by_cases hj : j<i
  · rw [show i=j+(i-j-1+1) by omega] at hv h
    exact False.elim (corto ini hv h)
  · rw [show j=j-i+i by omega] at h p ⊢
    exact largo ini ht hv h p

#print axioms contactos

theorem prolongar (v i : Nat) :
    iterar (i+1+5) (9*(64*v+2)+7)=iterar (i+1) (9*(18*v)+7) ∧
    peso (i+1+5) (9*(64*v+2)+7)≤i+1+2 := by
  have maximo : ∀ k x, peso k x≤k := by
    intro k
    induction k with
    | zero => intro x; simp [peso]
    | succ k ih => intro x; have := ih (T x); rw [peso]; omega
  rw [show i+1+5=6+i by omega, sumar,EntradaDirecta.sumarPeso,
      (izquierda v).1, (izquierda v).2,show i+1=1+i by omega, sumar]
  exact ⟨rfl,by have := maximo i (iterar 1 (9*(18*v)+7)); omega⟩

theorem escala (v : Nat) :
    9*(24*(64*v+2)+19)=32*(24*(18*v)+19)-5 ∧
    24*(18*v)+19<24*(64*v+2)+19 ∧ 24*(64*v+2)+19<4*(24*(18*v)+19) ∧
    9*(23*(64*v+2)+18)=32*(23*(18*v)+18) ∧ ¬36 ∣ 64*v+2 := by omega

#print axioms prolongar
#print axioms escala

open Copa UnaClase

def Par (t : Nat) := Junta (9*t+7) (81*t+64)

theorem fila : Todas ↔ ∀ t, Par t := by
  refine ⟨fun h t => UnaClase.reunion h (by omega) (by omega),?_⟩
  intro h
  apply VecinasLazo.nueve.mpr
  intro u e
  have p := h (u/9)
  unfold Par at p
  rwa [show 9*(u/9)+7=u by omega,show 81*(u/9)+64=9*u+1 by omega] at p

theorem mismo (v : Nat) : Par (18*v) ↔ Par (64*v+2) := by
  have p : Junta (9*(64*v+2)+7) (9*(18*v)+7) := ⟨6,1,(izquierda v).1⟩
  have q : Junta (81*(64*v+2)+64) (81*(18*v)+64) := ⟨5,0,(derecha v).1⟩
  exact ⟨fun h => TresUnos.trans p (TresUnos.trans h (SaltoTrece.vuelta q)),
    fun h => TresUnos.trans (SaltoTrece.vuelta p) (TresUnos.trans h q)⟩

theorem representantes : Todas ↔ ∀ t, ¬36 ∣ t → Par t := by
  refine ⟨fun h t _ => fila.mp h t,?_⟩
  intro h
  apply fila.mpr
  intro t
  by_cases g : 36 ∣ t
  · rw [show t=18*(t/18) by omega]
    exact (mismo _).mpr (h _ (escala _).2.2.2.2)
  · exact h t g

theorem iniciales : Todas ↔ ∀ t, t%64≠2 → Par t := by
  refine ⟨fun h t _ => fila.mp h t,?_⟩
  intro h
  apply fila.mpr
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases g : t%64=2
    · have a := ih (18*(t/64)) (by omega)
      have p := (mismo _).mp a
      rwa [show 64*(t/64)+2=t by omega] at p
    · exact h t g

theorem finales : Todas ↔ ∀ t, ¬18 ∣ t → Par t := by
  refine ⟨fun h t _ => fila.mp h t,?_⟩
  intro h
  have fuerza : ∀ n t, ¬Par t → 9^n ∣ 23*t+18 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t g
      have d : 18 ∣ t := Classical.byContradiction (fun e => g (h t e))
      obtain ⟨v,rfl⟩ := d
      have r := ih (64*v+2) (fun e => g ((mismo v).mpr e))
      apply ((show Nat.Coprime 9 32 by decide).pow_left (n+1)).dvd_of_dvd_mul_left
      rw [← (escala v).2.2.2.1,Nat.pow_succ']
      exact Nat.mul_dvd_mul_left _ r
  apply fila.mpr
  intro t
  apply Classical.byContradiction
  intro g
  have m := Nat.le_of_dvd (by omega : 0<23*t+18) (fuerza (23*t+18) t g)
  have c : ∀ n : Nat, n < 9^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ']; omega
  exact Nat.not_lt_of_le m (c _)

#print axioms mismo
#print axioms representantes
#print axioms iniciales
#print axioms finales

/- Ajustar las fechas sin imponer sincronía y sin limitar los pasos pares. -/
theorem extender {a b i j : Nat} (h : iterar i a=iterar j b) (d : Nat) :
    iterar (i+d) a=iterar (j+d) b := by rw [sumar,sumar,h]

theorem ajustarIzq (v k : Nat) (hk : 6≤k) :
    iterar k (9*(64*v+2)+7)=iterar (k-5) (9*(18*v)+7) := by
  have e := extender (izquierda v).1 (k-6)
  rwa [show 6+(k-6)=k by omega, show 1+(k-6)=k-5 by omega] at e

theorem ajustarDer (v k : Nat) (hk : 5≤k) :
    iterar k (81*(64*v+2)+64)=iterar (k-5) (81*(18*v)+64) := by
  have e := extender (i:=5) (j:=0) (b:=81*(18*v)+64) (derecha v).1 (k-5)
  rwa [show 5+(k-5)=k by omega, Nat.zero_add] at e

theorem trasladarPar {v i j H : Nat} (hi : i≤H) (hj : j≤H)
    (h : iterar i (9*(64*v+2)+7)=iterar j (81*(64*v+2)+64)) :
    ∃ a b, a≤H+1 ∧ b≤H+1 ∧ iterar a (9*(18*v)+7)=iterar b (81*(18*v)+64) := by
  let d := max (6-i) (5-j)
  have hd : 6≤i+d ∧ 5≤j+d ∧ d≤6 := by unfold d; omega
  have e := extender h d
  rw [ajustarIzq _ _ hd.1, ajustarDer _ _ hd.2.1] at e
  exact ⟨_,_,by omega,by omega,e⟩

theorem trasladarVisita {v i j H a m : Nat} (hi : i≤H) (hj : peso j a≤m)
    (h : iterar i (9*(64*v+2)+7)=iterar j a) :
    ∃ b c, 1≤b ∧ b≤H+1 ∧ peso c a≤m+6 ∧ iterar b (9*(18*v)+7)=iterar c a := by
  have maximo : ∀ k x, peso k x≤k := by
    intro k
    induction k with
    | zero => intro x; simp [peso]
    | succ k ih => intro x; have := ih (T x); rw [peso]; omega
  have e := extender h (6-i)
  rw [ajustarIzq _ _ (by omega)] at e
  refine ⟨_,_,by omega,by omega,?_,e⟩
  rw [EntradaDirecta.sumarPeso]
  have := maximo (6-i) (iterar j a)
  omega

theorem unicoAnterior {v H m : Nat}
    (cerrado : ∀ k, k≤64*v+2 → ∀ a, (a=9*k+7 ∨ a=81*k+64) →
      ∀ i j, 1≤i → i≤H+1 → peso j a≤m+6 → iterar i (9*(18*v)+7)=iterar j a →
      k=18*v ∨ k=64*v+2)
    {k a i j : Nat} (hk : k<64*v+2) (ha : a=9*k+7 ∨ a=81*k+64)
    (hi : i≤H) (hj : peso j a≤m) (h : iterar i (9*(64*v+2)+7)=iterar j a) :
    k=18*v := by
  obtain ⟨b,c,l,u,w,e⟩ := trasladarVisita hi hj h
  have := cerrado k (by omega) a ha b c l u w e
  omega

#print axioms trasladarPar
#print axioms trasladarVisita
#print axioms unicoAnterior

/- En el mismo bloque se puede usar un representante en dos papeles.
   En el siguiente sólo se puede cobrar la imagen de un omitido. -/
def codigo (t : Nat) := if 36 ∣ t then 2*(64*(t/18)+2)+1 else 2*t

theorem inyectivo {t s : Nat} (h : codigo t=codigo s) : t=s := by
  unfold codigo at h
  split at h <;> split at h <;> omega

theorem contar {l m : List Nat} (hl : l.Nodup) (h : ∀ t ∈ l, codigo t ∈ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp hl
    have ca := h a (by simp)
    have sub : ∀ t ∈ l, codigo t ∈ m.erase (codigo a) := by
      intro t ht
      have e : codigo t ≠ codigo a := fun u => ha ((inyectivo u) ▸ ht)
      exact (List.mem_erase_of_ne e).mpr (h t (by simp [ht]))
    have z := ih hu sub
    have pos : m.length ≠ 0 := by intro v; simp [List.length_eq_zero_iff.mp v] at ca
    rw [List.length_erase_of_mem ca] at z
    rw [List.length_cons]
    omega

def Borde (x t : Nat) :=
  ¬(Junta x (9*t+7) ↔ Junta x (81*t+64))

theorem conserva (x v : Nat) : Borde x (18*v) ↔ Borde x (64*v+2) := by
  have p : Junta (9*(64*v+2)+7) (9*(18*v)+7) := ⟨6,1,(izquierda v).1⟩
  have q : Junta (81*(64*v+2)+64) (81*(18*v)+64) := ⟨5,0,(derecha v).1⟩
  have r : ∀ {a b}, Junta a b → (Junta x b ↔ Junta x a) :=
    fun h => ⟨fun t => TresUnos.trans t (SaltoTrece.vuelta h), fun t => TresUnos.trans t h⟩
  unfold Borde
  rw [r p,r q]

def Cubre (x X : Nat) (l : List Nat) : Prop :=
  ∀ t, Borde x t → X≤24*t+19 → 24*t+19<32*X → ¬36 ∣ t → t ∈ l

theorem bloques {x X : Nat} {b d e : List Nat} (hb : b.Nodup)
    (h : ∀ t ∈ b, Borde x t ∧ X≤24*t+19 ∧ 24*t+19<32*X)
    (hd : Cubre x X d) (he : Cubre x (32*X) e) :
    b.length ≤ 2*d.length + e.length := by
  let l := (d.map (fun t => 2*t)) ++ (d++e).map (fun t => 2*t+1)
  have p : b.length ≤ l.length := by
    apply contar hb
    intro t ht
    obtain ⟨g,lo,hi⟩ := h t ht
    unfold l codigo
    rw [List.mem_append]
    split
    · next u =>
      right
      apply List.mem_map.mpr
      refine ⟨64*(t/18)+2,?_,rfl⟩
      have w := escala (t/18)
      have eq : t=18*(t/18) := by omega
      have fg := (conserva x (t/18)).mp (by rw [← eq]; exact g)
      rw [List.mem_append]
      by_cases c : 24*(64*(t/18)+2)+19<32*X
      · exact Or.inl (hd _ fg (by omega) c w.2.2.2.2)
      · exact Or.inr (he _ fg (by omega) (by omega) w.2.2.2.2)
    · next u => exact Or.inl (List.mem_map.mpr ⟨t,hd t g lo hi u,rfl⟩)
  simp only [l,List.length_append,List.length_map] at p
  omega

#print axioms bloques
end RelevoSiete
