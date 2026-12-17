/- Potencial hasta la primera visita positiva a 20 o 26 módulo 27.
   Se reserva 26 para tratar por separado su lazo impar. -/
import AnteriorImpar
namespace PesoVeintisiete
open Salidas Copa RaicesGrafo TerminalesHuella RedHuellas InduccionImpares
set_option maxHeartbeats 1800000

def peso (r : Nat) :=
  if r=1 ∨ r=7 ∨ r=10 ∨ r=16 ∨ r=19 ∨ r=25 then 729
  else if r=2 ∨ r=5 ∨ r=11 ∨ r=14 ∨ r=20 ∨ r=23 then 405
  else if r=26 then 125 else 225

def W (a : Nat) := peso (a%27)
def objetivo (a : Nat) := a%27=20 ∨ a%27=26

theorem tabla {a : Nat} (g : a%3≠0) (u : a%27≠26) (b : ¬objetivo (T a)) :
    (if a%2=0 then 5 else 16)*W (T a) ≤ 9*W a := by
  have f : ∀ r : Fin 54, r.val%3≠0 → r.val%27≠26 →
      T r.val%27≠20 → T r.val%27≠26 →
      (if r.val%2=0 then 5 else 16)*W (T r.val) ≤ 9*W r.val := by decide +kernel
  have e : T (a%54)%27=T a%27 := by unfold T; split <;> split <;> omega
  have z := f ⟨a%54,by omega⟩
  unfold W at *
  unfold objetivo at b
  simp only [e,show a%54%27=a%27 by omega,show a%54%3=a%3 by omega,
    show a%54%2=a%2 by omega] at z
  exact z g u (by omega) (by omega)

theorem baja {a : Nat} (q : 1<a) (g : a%3≠0) (u : a%27≠26) (b : ¬objetivo (T a)) :
    10*(W (T a)*T a) ≤ 9*(W a*a) := by
  have p := tabla g u b
  let m := if a%2=0 then 5 else 16
  have v : 10*T a≤m*a := by unfold m T; split <;> simp_all only [if_true,if_false] <;> omega
  calc
    _ = W (T a)*(10*T a) := by ac_rfl
    _ ≤ W (T a)*(m*a) := Nat.mul_le_mul_left _ v
    _ = m*W (T a)*a := by ac_rfl
    _ ≤ 9*W a*a := Nat.mul_le_mul_right _ p
    _ = _ := by ac_rfl

variable {k x : Nat}

theorem cuarenta (p : x%3≠0) (w : x%27≠26) (d : 1<x)
    (f : ∀ i, 0<i → i≤40 → 1<iterar i x ∧ ¬objetivo (iterar i x)) :
    10^40*(125*iterar 40 x) ≤ 9^40*(W x*x) := by
  have libreX (i : Nat) : iterar i x%3≠0 := by
    induction i with
    | zero => exact p
    | succ i ih => rw [sumar i 1]; change T (iterar i x)%3≠0; unfold T; split <;> omega
  have esc (i : Nat) (hi : i≤40) :
      10^i*(W (iterar i x)*iterar i x) ≤ 9^i*(W x*x) := by
    induction i with
    | zero => simp [iterar]
    | succ i ih =>
      have t : 1<iterar i x ∧ iterar i x%27≠26 := by
        by_cases z : i=0
        · subst i; exact ⟨d,w⟩
        have := f i (by omega) (by omega)
        unfold objetivo at this
        omega
      have j : iterar (i+1) x=T (iterar i x) := sumar i 1 x
      have r := (f (i+1) (by omega) hi).2
      rw [j] at r ⊢
      have s := baja t.1 (libreX i) t.2 r
      rw [Nat.pow_succ,Nat.pow_succ']
      calc
        _ = 10^i*(10*(W (T (iterar i x))*T (iterar i x))) := by ac_rfl
        _ ≤ 10^i*(9*(W (iterar i x)*iterar i x)) := Nat.mul_le_mul_left _ s
        _ = 9*(10^i*(W (iterar i x)*iterar i x)) := by ac_rfl
        _ ≤ 9*(9^i*(W x*x)) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ac_rfl
  have a := esc 40 (by decide)
  have m : 125≤W (iterar 40 x) := by unfold W peso; repeat' first | omega | split
  have := Nat.le_trans (Nat.mul_le_mul_left (10^40) (Nat.mul_le_mul_right (iterar 40 x) m)) a
  exact this

theorem cae (p : Lado k x) (d : 1<x)
    (f : ∀ i, 0<i → i≤40 → 1<iterar i x ∧ ¬objetivo (iterar i x)) :
    20*iterar 40 x < x := by
  have u : x%9=2 := by unfold Lado at p; omega
  have primero : W x=405 := by unfold W peso; repeat' first | omega | split
  have h := cuarenta (by omega) (by omega) d f
  rw [primero] at h
  omega

theorem general (p : x%3≠0) (w : x%27≠26) (d : 1<x)
    (f : ∀ i, 0<i → i≤40 → 1<iterar i x ∧ ¬objetivo (iterar i x)) :
    10*iterar 40 x < x := by
  have primero : W x≤729 := by unfold W peso; repeat' first | omega | split
  have h := cuarenta p w d f
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right x primero))
  omega

end PesoVeintisiete
#print axioms PesoVeintisiete.tabla
#print axioms PesoVeintisiete.baja
#print axioms PesoVeintisiete.cae
#print axioms PesoVeintisiete.general
#print axioms PesoVeintisiete.cuarenta
