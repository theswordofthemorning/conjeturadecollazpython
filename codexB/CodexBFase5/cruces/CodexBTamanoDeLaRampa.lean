import CodexBPrecioDeLaRampa

/- Codex B · Si hace falta certificar hasta la primera copia,
   se alarga la racha inicial antes de elegir el cociente. -/
namespace CodexBTamanoDeLaRampa
open Salidas (T iterar)
open Reinicios (peso)
open CodexBProlongaLaAltura (rampa subida)
open CodexBPrecioDeLaRampa (grande)
attribute [local irreducible] T iterar peso
variable {j y x a b k : ℕ} {L U : ℝ}

theorem maximo (j y : ℕ) : iterar j y+1≤2^j*(y+1) := by
  induction j generalizing y with
  | zero => simp [iterar]
  | succ j ih =>
    rw [iterar,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (by rw [T]; split_ifs <;> omega))

theorem primero (e : rampa j a b y x) (h : j+j+k+1≤a) : (j+1)*2^k≤y := by
  have d := Nat.le_of_dvd (by omega : 0 < iterar j y+1) (subida e).1
  have t := (Nat.pow_le_pow_right (by decide : 0<2) h).trans (d.trans (maximo _ _))
  rw [show j+j+k+1=j+(j+k+1) by omega,pow_add] at t
  have v := Nat.le_of_mul_le_mul_left t (by positivity : 0<2^j)
  have l := Nat.mul_le_mul_right (2^k) (show j+1≤2^j from Nat.lt_two_pow_self)
  rw [pow_succ,pow_add] at v
  have z : 0<2^j*2^k := by positivity
  omega

theorem umbral (h : L<U) : ∃ k : ℕ, ∀ {j a b y x}, j+j+k+1≤a →
    rampa j a b y x → grande j y L U := by
  obtain ⟨k,c⟩ := exists_nat_gt (3/(U-L))
  have r := (div_lt_iff₀ (sub_pos.mpr h)).mp c
  refine ⟨k,fun {j a b y x} p e=>?_⟩
  have t : ((j:ℝ)+1)*k≤y := by
    have v : (j+1)*k≤y := le_trans
      (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k)).le) (primero e p)
    exact_mod_cast v
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left t (sub_pos.mpr h).le)
  rw [mul_comm (U-L),mul_assoc,mul_comm (3:ℝ)]
  exact mul_lt_mul_of_pos_left r (by positivity)

end CodexBTamanoDeLaRampa
#print axioms CodexBTamanoDeLaRampa.primero
#print axioms CodexBTamanoDeLaRampa.umbral
