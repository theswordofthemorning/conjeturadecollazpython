/- Se alcanza un índice menor desde la fecha 40. El mismo camino
   es válido para los levantamientos de período 2^42, separando sus dos paridades. -/
import TestigoQuince
namespace CuarentaQuince
open Salidas TresUnos HuellaPrefijo VecinasPrefijo InduccionVecinas InduccionTresClases

def indice (t : Nat) := 12253269+2^43*t
def menor (t : Nat) := 3540909+3^26*t
def punto (t : Nat) := 254945465+8*3^28*t

theorem cuarenta (t : Nat) :
    iterar 40 (9*indice t+2)=punto t ∧ iterar 40 (81*indice t+20)=punto t := by
  have e : iterar 40 110279423=254945465 ∧ peso 40 110279423=26 ∧
      iterar 40 992514809=254945465 ∧ peso 40 992514809=24 := by decide +kernel
  rw [show 9*indice t+2=110279423+2^40*(72*t) by unfold indice; omega,
      show 81*indice t+20=992514809+2^40*(648*t) by unfold indice; omega,
      trasladar,trasladar,e.1,e.2.1,e.2.2.1,e.2.2.2]
  unfold punto
  constructor <;> omega

theorem salida (t : Nat) :
    Desde (punto t) (81*menor t+20) ∧ iterar 3 (punto t)=81*menor t+20 := by
  let a := 191209099+6*3^28*t
  have d : Baja (punto t) a := by
    unfold punto a
    exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have q : a%2=1 ∧ T a=81*menor t+20 := by
    unfold a menor T
    constructor
    · omega
    split <;> omega
  refine ⟨bajar d ⟨0,_,.fin _,Or.inr (Or.inl ⟨q.1,q.2.symm⟩)⟩,?_⟩
  change T (T (T (punto t)))=_
  rw [show T (T (punto t))=a by unfold T punto a; repeat' first | omega | split]
  exact q.2

theorem apoyo (t : Nat) {H : Nat} (h : 40≤H) :
    Apoyada (indice t) H (9*indice t+2) ∧ Apoyada (indice t) H (81*indice t+20) := by
  have u : ∀ z, iterar 40 z=punto t → Apoyada (indice t) H z := by
    intro z e
    exact ⟨menor t,81*menor t+20,by unfold menor indice; omega,Or.inr rfl,81*menor t+20,
      ⟨40,h,by rw [e]; exact (salida t).1⟩,
      0,by omega,base _⟩
  exact ⟨u _ (cuarenta t).1,u _ (cuarenta t).2⟩

def vecino (t : Nat) := 12253269+2^42+2^43*t
def otro (t : Nat) := 3812809365221+3^27*t
def sitio (t : Nat) := 254945465+4*3^28+8*3^28*t

theorem cuarentaVecino (t : Nat) :
    iterar 40 (9*vecino t+2)=sitio t ∧ iterar 40 (81*vecino t+20)=sitio t := by
  have e : iterar 40 110279423=254945465 ∧ peso 40 110279423=26 ∧
      iterar 40 992514809=254945465 ∧ peso 40 992514809=24 := by decide +kernel
  rw [show 9*vecino t+2=110279423+2^40*(36+72*t) by unfold vecino; omega,
      show 81*vecino t+20=992514809+2^40*(324+648*t) by unfold vecino; omega,
      trasladar,trasladar,e.1,e.2.1,e.2.2.1,e.2.2.2]
  unfold sitio
  constructor <;> omega

theorem salidaVecina (t : Nat) :
    Desde (sitio t) (9*otro t+2) ∧ iterar 3 (sitio t)=9*otro t+2 := by
  let a := 191209099+3^29+6*3^28*t
  have d : Baja (sitio t) a := by
    unfold sitio a
    exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have q : a%2=0 ∧ a/2=9*otro t+2 := by
    unfold a otro
    constructor <;> omega
  refine ⟨bajar d (bajar (Or.inl ⟨q.1,q.2.symm⟩) (base _)),?_⟩
  change T (T (T (sitio t)))=_
  rw [show T (T (sitio t))=a by unfold T sitio a; repeat' first | omega | split]
  unfold T
  rw [if_pos q.1]
  exact q.2

theorem apoyoVecino (t : Nat) {H : Nat} (h : 40≤H) :
    Apoyada (vecino t) H (9*vecino t+2) ∧ Apoyada (vecino t) H (81*vecino t+20) := by
  have u : ∀ z, iterar 40 z=sitio t → Apoyada (vecino t) H z := by
    intro z e
    exact ⟨otro t,9*otro t+2,by unfold otro vecino; omega,Or.inl rfl,9*otro t+2,
      ⟨40,h,by rw [e]; exact (salidaVecina t).1⟩,0,by omega,base _⟩
  exact ⟨u _ (cuarentaVecino t).1,u _ (cuarentaVecino t).2⟩

def cubre (d : Nat) := ∀ v, 0<v → Completa (12253269+2^d*v) (plazo (12253269+2^d*v))

theorem levantamiento : cubre 42 := by
  intro v p
  let k := 12253269+2^42*v
  have i : 2^42≤k := by unfold k; omega
  have e : 42≤k.log2 := (Nat.le_log2 (by omega)).mpr i
  have h : 40≤plazo k := by
    unfold plazo altura
    have := Nat.le_max_right 20 k.log2
    omega
  change Completa k (plazo k)
  apply Or.inl
  by_cases r : v%2=0
  · rw [show k=indice (v/2) by unfold k indice; omega] at h ⊢
    exact apoyo _ h
  rw [show k=vecino (v/2) by unfold k vecino; omega] at h ⊢
  exact apoyoVecino _ h

def borde := 604731407530069

theorem datos : borde=12253269+2^41*275 ∧ plazo borde=58 ∧
    iterar 15 (9*borde+2)=iterar 15 (81*borde+20) ∧
    iterar 14 (9*borde+2)≠iterar 14 (81*borde+20) := by decide +kernel

theorem minimo (c : Doble borde 58) {d : Nat} (w : cubre d) : 42≤d := by
  apply Nat.le_of_not_lt
  intro n
  have e : borde=12253269+2^d*(2^(41-d)*275) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,show d+(41-d)=41 by omega]
    exact datos.1
  have s := w (2^(41-d)*275) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
  rw [← e,datos.2.1] at s
  rcases s with ⟨a,_⟩|⟨_,a|a⟩
  · exact c.1 a
  · exact c.1 a
  · exact c.2 a

theorem todos (c : Doble borde 58) (d : Nat) : cubre d ↔ 42≤d := by
  refine ⟨minimo c,?_⟩
  intro h v g
  have s := levantamiento (2^(d-42)*v) (Nat.mul_pos (Nat.pow_pos (by decide)) g)
  rw [← Nat.mul_assoc,← Nat.pow_add,show 42+(d-42)=d by omega] at s
  exact s

theorem crece {k H L z : Nat} (l : H≤L) (a : Apoyada k H z) : Apoyada k L z := by
  obtain ⟨m,v,t,p,b,⟨i,r,u⟩,j,s,w⟩ := a
  exact ⟨m,v,t,p,b,⟨i,Nat.le_trans r l,u⟩,j,Nat.le_trans s l,w⟩

theorem plazoBase (c : Doble 12253269 39) (H : Nat) : Completa 12253269 H ↔ 40≤H := by
  constructor
  · intro a
    apply Nat.le_of_not_lt
    intro p
    have h : H≤39 := by omega
    rcases a with ⟨v,_⟩|⟨_,v|v⟩
    · exact c.1 (crece h v)
    · exact c.1 (crece h v)
    · exact c.2 (crece h v)
  intro h
  exact Or.inl (apoyo 0 h)

set_option maxRecDepth 8000 in
theorem posterior : 166225828666635<borde ∧
    iterar 135 (9*borde+2)=81*166225828666635+20 ∧
    iterar 135 (81*borde+20)=81*166225828666635+20 := by decide +kernel

#print axioms cuarentaVecino
#print axioms todos
#print axioms crece
#print axioms plazoBase
#print axioms posterior
#print axioms salidaVecina
#print axioms apoyoVecino
#print axioms datos
#print axioms minimo
#print axioms cuarenta
#print axioms salida
#print axioms apoyo
#print axioms levantamiento
end CuarentaQuince
