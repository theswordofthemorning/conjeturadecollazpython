import CodexBCuentaLosDosRelojes

/- Codex B · Ley conjunta con constantes enteras, sin supuestos
   sobre ciclos, divergencias ni uniformidad de los socios. -/
namespace CodexBCotaDosRelojes
open Finset CodexBCuentaLosDosRelojes
open scoped Classical
variable {k D K N M : ℕ}

theorem prefijo (K : ℕ) (l : N≤M) : #(errores K N) ≤ #(errores K M) :=
  card_le_card (filter_subset_filter _ (range_mono l))

theorem varios (h : 0<K) (q : 26*k≤K) (D : ℕ) :
    #(errores K (2^D))*2^k ≤ 2*6^K*2^k+16*2^D*(K+2) := by
  induction D with
  | zero =>
    have v : #(errores K (2^0))≤2*6^K := by
      apply (card_filter_le _ _).trans
      rw [card_range,pow_zero]
      exact Nat.succ_le_of_lt (by positivity)
    exact (Nat.mul_le_mul_right _ v).trans (Nat.le_add_right _ _)
  | succ D ih =>
    rcases lt_or_ge (6^K) (2^D) with l|l
    · apply (binario h q l).trans
      rw [pow_succ]
      linarith only [ih]
    have v : #(errores K (2^(D+1)))≤2*6^K := by
      apply (card_filter_le _ _).trans
      rw [card_range,pow_succ']
      exact Nat.mul_le_mul_left _ l
    exact (Nat.mul_le_mul_right _ v).trans (Nat.le_add_right _ _)

theorem cuenta (h : 0<K) (q : 26*k≤K) (N : ℕ) :
    #(errores K N)*2^k ≤ 2*6^K*2^k+32*(K+2)*N := by
  by_cases l : N=0
  · simp [l,errores]
  let D := Nat.log 2 N
  have v : 2^D≤N := Nat.pow_log_le_self 2 l
  have w : N<2^(D+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.mul_le_mul_right _ (prefijo K w.le)).trans
  apply (varios h q _).trans
  rw [pow_succ]
  exact Nat.add_le_add_left (by
    rw [show 16*(2^D*2)*(K+2)=32*(K+2)*2^D by ring]
    exact Nat.mul_le_mul_left _ v) _

theorem seis (k : ℕ) : 6^(52*k)*2^k≤2^(136*k) := by
  rw [pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) _

theorem uniforme (a : 0<k) (l : 2^(136*k)≤N) :
    #(errores (52*k) N)*2^k ≤ 866*N := by
  have u := cuenta (K:=52*k) (k:=2*k) (by omega) (by omega) N
  rw [show 2*k=k+k by omega,pow_add 2 k k,←mul_assoc,←mul_assoc (2*6^_)] at u
  have t : 2*k≤2^k := by
    cases k with
    | zero => simp
    | succ k =>
      have b : k<2^k := Nat.lt_two_pow_self
      rw [pow_succ];omega
  have p : 32*(52*k+2)≤864*2^k := by omega
  have w := (seis k).trans l
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^k by positivity)
  calc
    _ ≤ _ := u
    _ ≤ 2*N*2^k+(864*2^k)*N := Nat.add_le_add (by
      rw [mul_assoc 2 (6^_)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)) (Nat.mul_le_mul_right _ p)
    _ = _ := by ring

end CodexBCotaDosRelojes

#print axioms CodexBCotaDosRelojes.varios
#print axioms CodexBCotaDosRelojes.cuenta
#print axioms CodexBCotaDosRelojes.seis
#print axioms CodexBCotaDosRelojes.uniforme
