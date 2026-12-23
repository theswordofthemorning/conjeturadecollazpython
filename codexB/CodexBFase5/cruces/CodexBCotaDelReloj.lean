import CodexBErroresDelReloj
import Mathlib.Data.Nat.Log

/- Codex B · Excepciones simultáneas para todos los instantes.
   El factor K+2 viene de la fecha del último tramo y del propio origen.
   Un segundo enunciado usa K=52k para absorberlo en una potencia. -/
namespace CodexBCotaDelReloj
open scoped Classical
open Finset CodexBErroresDelReloj
variable {k D K N M : ℕ}

theorem prefijo (K : ℕ) (l : N≤M) : #(errores K N) ≤ #(errores K M) :=
  card_le_card (filter_subset_filter _ (range_mono l))

theorem varios (h : 0<K) (q : 26*k≤K) (D : ℕ) :
    #(errores K (2^D))*2^k ≤ 2^(K+k)+4*2^D*(K+2) := by
  induction D with
  | zero =>
    have v : #(errores K (2^0))≤2^K := by
      apply (card_filter_le _ _).trans
      simpa only [card_range] using (Nat.pow_le_pow_right (by decide : 0<2) (Nat.zero_le K))
    exact (Nat.mul_le_mul_right _ v).trans (by rw [pow_add];omega)
  | succ D ih =>
    rcases le_total K (D+1) with l|l
    · apply (binario h q l).trans
      rw [pow_succ]
      linarith only [ih]
    have v : #(errores K (2^(D+1)))≤2^K := by
      apply (card_filter_le _ _).trans
      rw [card_range]
      exact Nat.pow_le_pow_right (by decide) l
    exact (Nat.mul_le_mul_right _ v).trans (by rw [pow_add];omega)

theorem cuenta (h : 0<K) (q : 26*k≤K) (N : ℕ) :
    #(errores K N)*2^k ≤ 2^(K+k)+8*(K+2)*N := by
  by_cases l : N=0
  · simp [l,errores]
  let D := Nat.log 2 N
  have v : 2^D≤N := Nat.pow_log_le_self 2 l
  have w : N<2^(D+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.mul_le_mul_right _ (prefijo K w.le)).trans
  apply (varios h q _).trans
  rw [pow_succ]
  exact Nat.add_le_add_left (by
    rw [show 4*(2^D*2)*(K+2)=8*(K+2)*2^D by ring]
    exact Nat.mul_le_mul_left _ v) _

theorem uniforme (a : 0<k) (l : 2^(54*k)≤N) :
    #(errores (52*k) N)*2^k ≤ 217*N := by
  have u := cuenta (K:=52*k) (k:=2*k) (by omega) (by omega) N
  rw [show 52*k+2*k=54*k by omega,show 2*k=k+k by omega,pow_add 2 k k,←mul_assoc] at u
  have t : 2*k≤2^k := by
    induction k with
    | zero => simp
    | succ k _ =>
      have b : k<2^k := Nat.lt_two_pow_self
      rw [pow_succ];omega
  have p : 1+8*(52*k+2)≤217*2^k := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^k by positivity)
  calc
    _ ≤ _ := u
    _ ≤ (1+8*(52*k+2))*N := by rw [add_mul,one_mul];omega
    _ ≤ _ := by rw [mul_right_comm 217];exact Nat.mul_le_mul_right _ p

end CodexBCotaDelReloj

#print axioms CodexBCotaDelReloj.varios
#print axioms CodexBCotaDelReloj.cuenta
#print axioms CodexBCotaDelReloj.uniforme
