/- Saltos de longitud elegida por cada miembro de una progresión. -/
import SaltoTrece

namespace BloquesTrece
open Salidas Copa TresUnos SaltoTrece

theorem giro (k : Nat) : ∃ a, 9^(2^k)=1+2^(k+3)*(2*a+1) := by
  induction k with
  | zero => exact ⟨0,by decide⟩
  | succ k ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨a+2^(k+1)*(2*a+1)*(2*a+1),?_⟩
    rw [Nat.pow_succ 2 k, Nat.pow_mul,Nat.pow_two,h,
        show k+1+3=k+3+1 by omega,Nat.pow_succ 2 (k+3), Nat.pow_add 2 k 3]
    simp only [Nat.pow_succ]
    grind

theorem alcanza (w r k : Nat) (hw : w%2=1) (hr : w%8=r%8) :
    ∃ i t, 9^i*w = r+2^(k+3)*t := by
  induction k with
  | zero =>
    have h0 : r < 9^r*w := by
      have h1 : r < 2^r := Nat.lt_two_pow_self
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans
        (Nat.pow_le_pow_left (by decide) r) (Nat.le_mul_of_pos_right _ (by omega)))
    have h2 : 9^r*w%8 = w%8 := by rw [Nat.mul_mod,Nat.pow_mod]; simp
    exact ⟨r,(9^r*w-r)/8,by omega⟩
  | succ k ih =>
    obtain ⟨i,t,he⟩ := ih
    rw [show k+1+3=k+3+1 by omega,Nat.pow_succ]
    by_cases ht : t%2=0
    · exact ⟨i,t/2,by rw [Nat.mul_assoc,show 2*(t/2)=t by omega]; exact he⟩
    obtain ⟨a,ha⟩ := giro k
    have hp : (2*a+1)*(9^i*w)%2=1 := by
      rw [Nat.mul_mod,Nat.mul_mod (9^i),Nat.pow_mod,hw]
      have hh : (2*a+1)%2=1 := by omega
      simp [hh]
    refine ⟨2^k+i,(t+(2*a+1)*(9^i*w))/2,?_⟩
    rw [Nat.pow_add, Nat.mul_assoc,ha,
        Nat.mul_assoc (2^(k+3)) 2,show 2*((t+(2*a+1)*(9^i*w))/2)=t+(2*a+1)*(9^i*w) by omega,
        Nat.add_mul, Nat.one_mul,Nat.mul_assoc,Nat.mul_add (2^(k+3)),← Nat.add_assoc,he]

def Bloque (w D : Nat) : Prop :=
  ∀ j, j<D → Junta (w-1) (9^j*w-1)

def Saltos (D : Nat) : Prop :=
  ∀ w : Nat, w%12=9 → ∃ j, 1≤j ∧ j≤D ∧ Junta (w-1) (9^j*w-1)

theorem retrocede {D w : Nat} (h : Saltos D) (hw : w%12=9)
    (ha : Bloque (9*w) D) : Bloque w D := by
  obtain ⟨d,hd,hd',he⟩ := h w hw
  have uno : Junta (w-1) (9*w-1) := by
    have h1 := ha (d-1) (by omega)
    rw [← Nat.mul_assoc, ← Nat.pow_succ, show (d-1).succ=d by omega] at h1
    exact trans he (vuelta h1)
  intro i hi
  cases i with
  | zero => exact ⟨0,0,by simp⟩
  | succ i =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact trans uno (ha i (by omega))

theorem transportar {w D : Nat} (h : Saltos D) (hw : w%12=9) (i : Nat)
    (ha : Bloque (9^i*w) D) : Bloque w D := by
  induction i generalizing w with
  | zero => simpa using ha
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at ha
    exact retrocede h hw (ih (by omega) ha)

def Tabla (r h D : Nat) : Prop :=
  ∀ j : Fin D, iterar h (9^j.val*r-1) = iterar h (r-1) ∧
    3^(peso h (9^j.val*r-1))*9^j.val = 3^(peso h (r-1))

theorem clase {r h D : Nat} (hr : 0<r) (ht : Tabla r h D) (t : Nat) :
    Bloque (r+2^h*t) D := by
  intro j hj
  have h1 : 0 < 9^j*r := Nat.mul_pos (Nat.pow_pos (by decide)) hr
  obtain ⟨he,hp⟩ := ht ⟨j,hj⟩
  change iterar h (9^j*r-1) = iterar h (r-1) at he
  change 3^(peso h (9^j*r-1))*9^j = 3^(peso h (r-1)) at hp
  refine ⟨h,h,?_⟩
  rw [Nat.mul_add, Nat.mul_left_comm (9^j) (2^h),
      show r+2^h*t-1=r-1+2^h*t by omega,
      show 9^j*r+2^h*(9^j*t)-1=9^j*r-1+2^h*(9^j*t) by omega,
      trasladar,trasladar,he,← Nat.mul_assoc,hp]

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
theorem par : Tabla 1161934272546705 51 7 := by
  unfold Tabla
  decide +kernel

theorem impar : Tabla 10167968363022992782821 77 7 := by
  unfold Tabla
  decide +kernel


theorem siete (w : Nat) (hw : w%4=1) : ∃ i, Bloque (9^i*w) 7 := by
  rcases (show w%8=1 ∨ w%8=5 by omega) with h|h
  · obtain ⟨i,t,ht⟩ := alcanza w 1161934272546705 48 (by omega) (by omega)
    exact ⟨i,ht.symm ▸ clase (by decide) par t⟩
  · obtain ⟨i,t,ht⟩ := alcanza w 10167968363022992782821 74 (by omega) (by omega)
    exact ⟨i,ht.symm ▸ clase (by decide) impar t⟩

theorem salto_uno (h : Saltos 7) (w : Nat) (hw : w%12=9) :
    Junta (w-1) (9*w-1) := by
  obtain ⟨i,hi⟩ := siete w (by omega)
  simpa using transportar h hw i hi 1 (by decide)

theorem equivalencia : (∀ n, 0<n → Llega n) ↔ Saltos 7 := by
  constructor
  · intro h w hw
    obtain ⟨i,hi⟩ := h (w-1) (by omega)
    obtain ⟨j,hj⟩ := h (9^1*w-1) (by omega)
    exact ⟨1,by decide,by decide,i,j,hi.trans hj.symm⟩
  intro h
  apply SaltoTrece.equivalencia.mpr
  intro n hn
  have salto : ∀ i w : Nat, w%12=9 → Junta (w-1) (9^i*w-1) := by
    intro i
    induction i with
    | zero => exact fun w _ => ⟨0,0,by simp⟩
    | succ i ih =>
      intro w hw
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact trans (salto_uno h w hw) (ih _ (by omega))
  have hs := salto 7 (3*n) (by omega)
  have hv := pareja (3^14*n) (by omega)
  rw [show 9^7*(3*n) = 3*(3^14*n) by omega] at hs
  exact trans hs (vuelta hv)

#print axioms siete
#print axioms equivalencia
end BloquesTrece
