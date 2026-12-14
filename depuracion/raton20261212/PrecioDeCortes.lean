/- Pérdida de exponente explícita para una lista de longitud acotada. -/
import CadenaDeCortes

namespace CadenaDeCortes

theorem factor_le {z : Termino} {xs : List Termino} (h : z ∈ xs) :
    factor z ≤ precio xs := by
  have hs : [z].Sublist xs := by
    induction xs with
    | nil => cases h
    | cons a ys ih =>
      rcases List.mem_cons.mp h with ha|ha
      · subst a
        exact List.Sublist.cons_cons _ (List.nil_sublist _)
      · exact (ih ha).cons _
  simpa [precio] using precio_mono hs

theorem altura {j : Nat} {xs : List Termino} (hp : precio xs ≤ 2^j)
    (h : ∀ z ∈ xs, z.t≤j ∧ z.q≤j) : ∀ z ∈ xs, (valor z).natAbs ≤ 12^j := by
  intro z hz
  have h₁ := Nat.pow_le_pow_right (by decide : 0<2) (h z hz).1
  have h₂ := Nat.pow_le_pow_right (by decide : 0<3) (h z hz).2
  have h₃ := Nat.le_trans (Nat.le_trans (Nat.le_max_right 1 _) (factor_le hz)) hp
  have hm := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  rw [← Nat.mul_pow,← Nat.mul_pow] at hm
  unfold valor
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact hm

theorem precio_total {j R r K : Nat} {xs : List Termino} (he : Estimacion R r K)
    (hr : 4*R≤r) (hc : Cadena xs j) (hl : xs.length ≤ R)
    (h : ∀ z ∈ xs, z.t≤j ∧ z.q≤j) :
    2^((r-4*R)*j) ≤ K^R * (precio xs)^r := by
  by_cases hp : precio xs ≤ 2^j
  · have ht := propagar he (Nat.pow_pos (by decide : 0<12)) hc hl (altura hp h)
    have hz := Nat.pow_le_pow_left (by decide : 12 ≤ 2^4) j
    have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_left K hz) xs.length
    have hu := Nat.le_trans hm (Nat.pow_le_pow_right
      (Nat.mul_pos he.1 (Nat.pow_pos (Nat.pow_pos (by decide)))) hl)
    have hf := Nat.le_trans ht (Nat.mul_le_mul_right _ hu)
    rw [Nat.mul_pow K,← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm (K^R),Nat.mul_assoc] at hf
    have hh : r*j = 4*j*R+(r-4*R)*j := by
      rw [Nat.sub_mul,Nat.mul_right_comm 4]
      have := Nat.mul_le_mul_right j hr
      omega
    rw [hh,Nat.pow_add,← Nat.mul_assoc 4 j R] at hf
    exact Nat.le_of_mul_le_mul_left hf (Nat.two_pow_pos _)
  · have hu := Nat.pow_le_pow_left (Nat.le_of_not_ge hp) r
    rw [← Nat.pow_mul,Nat.mul_comm j r] at hu
    exact Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (Nat.sub_le _ _)))
      (Nat.le_trans hu (Nat.le_mul_of_pos_left _ (Nat.pow_pos he.1)))

theorem anadir {xs : List Termino} {j : Nat} {z : Termino}
    (hc : Cadena xs z.t) (hn : Enlace (xs++[z]) j) :
    Cadena (xs++[z]) j := by
  refine ⟨hn,?_⟩
  intro as w bs ha
  rcases List.append_eq_append_iff.mp ha with ⟨cs,he,hs⟩|⟨cs,he,hs⟩
  · cases cs with
    | nil =>
      simp only [List.append_nil] at he
      simp only [List.nil_append,List.cons.injEq] at hs
      rw [he,← hs.1]
      exact hc.1
    | cons c cs =>
      have := congrArg List.length hs
      simp at this
  · cases cs with
    | nil =>
      simp only [List.append_nil] at he
      simp only [List.nil_append,List.cons.injEq] at hs
      rw [← he,hs.1]
      exact hc.1
    | cons c cs =>
      simp only [List.cons_append,List.cons.injEq] at hs
      rw [hs.1]
      exact hc.2 as c cs he

#print axioms precio_total
#print axioms anadir
end CadenaDeCortes
