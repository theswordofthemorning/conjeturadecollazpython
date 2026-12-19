import CabeceraMixta

/-!
  Coste explícito de los bloques. Se absorbe en el periodo la
  potencia de tres de la función φ del módulo auxiliar.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

theorem ancho (hm : 0<m) (h2 : Nat.Coprime 2 m)
    (ht : m.totient=3^h*u) (hu : ¬3 ∣ u) (P : ℕ) :
    Espacio m (P+h) m.totient (6*3^P*m.totient) := by
  let L := 6*3^P*m.totient
  have ht0 := Nat.totient_pos.mpr hm
  have ha : 2*3^(P+h+1) ∣ L := by
    refine ⟨u,?_⟩
    unfold L
    rw [ht,pow_succ,pow_add]
    ring
  have hb : m.totient ∣ L := dvd_mul_left _ _
  have hc := Nat.ModEq.pow_totient h2
  refine ⟨hm,h2,ht0,?_,hc,?_,?_,?_⟩
  · intro hd
    have hn : 3^(h+1) ∣ m.totient := (pow_dvd_pow 3 (by omega : h+1≤P+h+1)).trans hd
    rw [ht,pow_succ] at hn
    exact hu (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^h) hn)
  · exact Nat.le_of_dvd (by positivity) (Nat.lcm_dvd ha hb)
  · exact (potencia hc (Nat.modEq_zero_iff_dvd.mpr hb)).trans (by rw [pow_zero])
  have hh : 2^(2*3^(P+h)) ≡ 1 [MOD 3^(P+h+1)] := by
    rw [Nat.mul_comm,←Nat.totient_prime_pow_succ Nat.prime_three]
    exact Nat.ModEq.pow_totient ((show Nat.Coprime 2 3 by decide).pow_right _)
  have he : 2*3^(P+h) ∣ L := (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _))).trans ha
  exact (potencia hh (Nat.modEq_zero_iff_dvd.mpr he)).trans (by rw [pow_zero])

theorem comparar (p : ℕ) : (6*p+8)*3^p ≤ 12*4^p := by
  induction p with
  | zero => decide
  | succ p ih =>
    by_cases hp : p<2
    · interval_cases p <;> decide
    calc
      _ = ((6*(p+1)+8)*3)*3^p := by rw [pow_succ];ring
      _ ≤ ((6*p+8)*4)*3^p := Nat.mul_le_mul_right _ (by omega)
      _ = (6*p+8)*3^p*4 := by ring
      _ ≤ 12*4^p*4 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ];ring

#print axioms ancho
#print axioms comparar
end
end Destino
