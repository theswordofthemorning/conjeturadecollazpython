import LecturaImpar

/-!
  La serie de supervivencia de toda pareja inicialmente distinta diverge.
  También diverge la armónica al leer la longitud binaria del parámetro
  en una progresión de paso impar, incluso separando los niveles.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple Finset Auditoria TresPistas
open scoped Classical
variable {p q : Pt} {w : ℕ}

theorem parcial_raiz (hd : p≠q) (n : ℕ) :
    (n:ℝ) ≤ 2*∑ k ∈ range (n^2), survive k p q := by
  rcases Nat.eq_zero_or_pos n with e|e
  · simp [e]
  have h (k : ℕ) (hk : k ∈ range (n^2)) : 1 ≤ 2*(n:ℝ)*survive k p q := by
    have ha : Real.sqrt (1+3*(k:ℝ)) ≤ 2*(n:ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hb : (k:ℝ)+1 ≤ n^2 := by exact_mod_cast mem_range.mp hk
      linarith only [hb,Nat.cast_nonneg (α:=ℝ) k]
    exact (raiz k hd).trans (mul_le_mul_of_nonneg_right ha (survive_nonneg _ _ _))
  have hu := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,←mul_sum] at hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr e)
  linarith only [hu]

theorem media_infinita (hd : p≠q) : ¬ Summable (fun k => survive k p q) := by
  intro hs
  obtain ⟨n,hn⟩ := exists_nat_gt (2*∑' k, survive k p q)
  exact hn.not_ge ((parcial_raiz hd n).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun _ _ => survive_nonneg _ _ _)) (by norm_num)))

def persisten (p q : Pt) (w c x : ℕ) :=
  ¬juntas (Nat.log 2 x) (c+w*x) p q

theorem octava_inferior (hw : Odd w) (c k : ℕ) (p q : Pt) :
    survive k p q ≤
      2*∑ x ∈ Ico (2^k) (2^(k+1)), costeQ (persisten p q w c) x := by
  let g := fun j r => if walk j r p = walk j r q then (0:ℝ) else 1
  have h : ∀ j n r, g j (2^j*n+r) = g j r := by
    intro j n r
    simp only [g,periodo]
  change media g k ≤ _
  rw [←gira_media h hw c,media,sum_div,sum_Ico_eq_sum_range,
    show 2^(k+1)-2^k=2^k by rw [pow_succ]; omega,mul_sum]
  apply sum_le_sum
  intro i hi
  have e : c+w*(2^k+i)=2^k*w+(c+w*i) := by ring
  have hp : persisten p q w c (2^k+i) ↔ walk k (c+w*i) p ≠ walk k (c+w*i) q := by
    simp only [persisten,juntas,ventana (mem_range.mp hi),e,periodo]
  by_cases he : walk k (c+w*i) p = walk k (c+w*i) q
  · simp [costeQ,hp,gira,g,he]
  simp only [costeQ,hp,ne_eq,he,not_false_eq_true,ite_true,gira,g,ite_false]
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show 2^k+i ≤ 2*2^k by have := mem_range.mp hi; omega)

theorem acumulada_inferior (hw : Odd w) (c n : ℕ) (p q : Pt) :
    (∑ k ∈ range n, survive k p q) ≤
      2*∑ x ∈ range (2^n), costeQ (persisten p q w c) x := by
  induction n with
  | zero => simp [costeQ]
  | succ n ih =>
    have ht : 2^n ≤ (2:ℕ)^(n+1) := by rw [pow_succ]; omega
    rw [←sum_range_add_sum_Ico _ ht,sum_range_succ,mul_add]
    exact add_le_add ih (octava_inferior hw c n p q)

theorem armonica (hw : Odd w) (c : ℕ) (hd : p≠q) :
    ¬ Summable (costeQ (persisten p q w c)) := by
  intro hs
  apply media_infinita hd
  apply summable_of_sum_range_le (c:=2*∑' x, costeQ (persisten p q w c) x)
    (fun _ => survive_nonneg _ _ _)
  intro n
  exact (acumulada_inferior hw c n p q).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun _ _ => coste_positivo _ _)) (by norm_num))

def abiertos (p q : Pt) (w c B x : ℕ) :=
  let k := Nat.log 2 x
  B < gap (walk k (c+w*x) p) (walk k (c+w*x) q)

theorem apertura (hw : Odd w) (c B : ℕ) (hd : p≠q) :
    ¬ Summable (costeQ (abiertos p q w c B)) := by
  intro hs
  apply armonica hw c hd
  refine suma_subconjunto ?_ (Fibras.serie_union hs (banda_impar hw c B p q))
  intro x h
  by_cases ht : abiertos p q w c B x
  · exact .inl ht
  exact .inr ⟨h,le_of_not_gt ht⟩

#print axioms parcial_raiz
#print axioms media_infinita
#print axioms octava_inferior
#print axioms acumulada_inferior
#print axioms armonica
#print axioms apertura
end Parejas
