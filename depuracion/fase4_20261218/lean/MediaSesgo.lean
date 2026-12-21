import MatrizCritica

/- Sumas sobre progresiones aritméticas. Solo se parte una única
   palabra de longitud acotada por la escala de la ventana. -/
namespace Visitas
open Salidas Reinicios Finset
noncomputable section
variable {L b h : ℕ}

theorem pares (f : ℕ → ℝ) (n : ℕ) :
    (∑ i∈range (2*n), f i) =
    (∑ i∈range n, f (2*i+0)) + ∑ i∈range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ,add_zero]
    ring

theorem cambio (a b i : ℕ) :
    (a+2*b*i)%2 = a%2 ∧ T (a+2*b*i) = T a+(3^(a%2)*b)*i := by
  simpa only [pow_zero,one_mul,mul_assoc] using bit a 0 (b*i)

theorem cambia_paso (a : ℕ) (hb : b%2=1) : (3^(a%2)*b)%2=1 := by
  rw [Nat.mul_mod,hb]
  norm_num [Nat.pow_mod]

theorem misma_suma (f : ℕ → ℝ) (a : ℕ) (hb : b%2=1) :
    f (a%2) + f ((a+b)%2) = f 0 + f 1 := by
  rcases show a%2=0 ∧ (a+b)%2=1 ∨ a%2=1 ∧ (a+b)%2=0 by omega with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]
  · rw [u,v,add_comm]

theorem media_sesgo (a : ℕ) (hb : b%2=1) (hl : h≤L) :
    (∑ i∈range (2^L), sesgo h (a+b*i))=(2:ℝ)^L := by
  induction h generalizing a b L with
  | zero =>
    simp [sesgo,peso]
  | succ h ih =>
    cases L with
    | zero => omega
    | succ L =>
      have rama (e : ℕ) :
          (∑ i∈range (2^L), sesgo (h+1) (a+b*(2*i+e))) =
          (17/10:ℝ)^((a+b*e)%2)/(27/20) * 2^L := by
        rw [←ih (T (a+b*e)) (cambia_paso (a+b*e) hb) (by omega : h≤L),mul_sum]
        apply sum_congr rfl
        intro i _
        have d : a+b*(2*i+e)=a+b*e+2*b*i := by ring
        rw [d,sesgo_paso,(cambio (a+b*e) b i).1,(cambio (a+b*e) b i).2]
      rw [pow_succ' 2,pares,rama 0,rama 1]
      simp only [mul_zero,add_zero,mul_one]
      rw [←add_mul,←add_div,misma_suma (fun n => (17/10:ℝ)^n) a hb,pow_succ]
      ring

theorem media_fija (a : ℕ) (hb : b%2=1) (hl : h≤L) :
    (∑ i∈range (2^L), sesgo h (a+2*b*i)) ≤ 2*(2:ℝ)^L := by
  cases h with
  | zero =>
    simp [sesgo,peso]
  | succ h =>
    have e : (∑ i∈range (2^L), sesgo (h+1) (a+2*b*i)) =
        (17/10:ℝ)^(a%2)/(27/20)*2^L := by
      rw [←media_sesgo (T a) (cambia_paso a hb) (by omega : h≤L),mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sesgo_paso,(cambio a b i).1,(cambio a b i).2]
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases Nat.mod_two_eq_zero_or_one a with g|g <;> rw [g] <;> norm_num

def normaliza (a : Regla) : ℝ := 2/vector a 0 + 2/vector a 1

theorem normaliza_pos (a : Regla) : 0 < normaliza a :=
  add_pos (div_pos (by norm_num) (vector_pos a 0)) (div_pos (by norm_num) (vector_pos a 1))

theorem normaliza_vale (a : Regla) (x : ℕ) : 2 ≤ normaliza a * vector a (x%2) := by
  have p := vector_pos a 0
  have t := vector_pos a 1
  unfold normaliza
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [e,add_mul,div_mul_cancel₀ _ p.ne']
    exact le_add_of_nonneg_right (by positivity)
  · rw [e,add_mul,div_mul_cancel₀ _ t.ne']
    exact le_add_of_nonneg_left (by positivity)

end
end Visitas

#print axioms Visitas.media_sesgo
#print axioms Visitas.media_fija
#print axioms Visitas.normaliza_vale
