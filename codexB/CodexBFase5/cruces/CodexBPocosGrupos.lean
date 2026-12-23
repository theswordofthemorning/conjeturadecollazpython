import CodexBInversasPorFecha

/- Codex B · En cualquier intervalo de longitud N, sin condición
   en el extremo izquierdo, se mide la parte cubierta por una lista
   arbitraria de grupos. Los centros pueden elegirse a posteriori. -/
namespace CodexBPocosGrupos
open Finset
open CodexBRedDePlazo (grupo)
open CodexBRedPorPrimerCorte (sigue)
open CodexBVentanaPorCortes (aumenta visto)
open CodexBCorteObligado (L)
open CodexBInversasPorFecha (con_corte sin_corte)
open scoped Classical
variable {D : ℕ}

def cubre (D : ℕ) (F : Finset ℕ) (x : ℕ) := ∃ z∈F, grupo D x z
noncomputable def cuenta (D a N : ℕ) (F : Finset ℕ) :=
    #((range N).filter (fun x=>cubre D F (a+x)))

theorem temprano (a d : ℕ) (s : Finset ℕ) (z : ℕ)
    (p : ∀ x∈s, grupo 44 (a+x) z ∧ ¬sigue (visto 44) (a+x) d) :
    #s<2^d := by
  have f : #s = #(s.image (a+·)) :=
    (card_image_iff.mpr (fun _ _ _ _ h=>Nat.add_left_cancel h)).symm
  rw [f]
  apply con_corte (z:=z)
  intro y h
  obtain ⟨x,g,rfl⟩ := mem_image.mp h
  exact p x g

theorem finita (l : D≤44) (a N n : ℕ) (F : Finset ℕ) :
    cuenta D a N F≤(L-1)^n*(N/L^n+1)+#F*L^n := by
  let t := (range N).filter (fun x=>sigue (visto 44) (a+x) (43*n))
  let s (z : ℕ) := (range N).filter (fun x=>grupo 44 (a+x) z ∧ ¬sigue (visto 44) (a+x) (43*n))
  have h : ((range N).filter (fun x=>cubre D F (a+x))) ⊆ t ∪ F.biUnion s := by
    intro x b
    obtain ⟨e,z,j,g⟩ := mem_filter.mp b
    by_cases c : sigue (visto 44) (a+x) (43*n)
    · exact mem_union_left _ (mem_filter.mpr ⟨e,c⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,j,mem_filter.mpr ⟨e,aumenta l g,c⟩⟩)
  apply le_trans (card_le_card h)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply sin_corte a
    intro x g
    exact ⟨mem_range.mp (mem_filter.mp g).1,(mem_filter.mp g).2⟩
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _z ∈ F, L^n := by
      apply sum_le_sum
      intro z _
      rw [L,←pow_mul]
      exact (temprano a _ (s z) z fun _ h=>(mem_filter.mp h).2).le
    _ = #F*L^n := by rw [sum_const,smul_eq_mul]

noncomputable def tasa : ℝ := (↑(L-1:ℕ):ℝ)/L
theorem dentro : 0≤tasa ∧ tasa<1 := by
  have p : 0<(L:ℝ) := by exact_mod_cast (by decide : 0<L)
  unfold tasa
  exact ⟨by positivity,(div_lt_one p).mpr (by exact_mod_cast (by decide : L-1<L))⟩

theorem real (l : D≤44) (a N n : ℕ) (F : Finset ℕ) :
    (cuenta D a N F:ℝ)≤tasa^n*N + (1+(#F:ℝ))*(L:ℝ)^n := by
  have u : (cuenta D a N F:ℝ) ≤
      ((↑(L-1:ℕ):ℝ))^n*((↑(N/L^n):ℝ)+1)+(#F:ℝ)*(L:ℝ)^n := by
    exact_mod_cast finita l a N n F
  have m : ((↑(L-1:ℕ):ℝ))^n≤(L:ℝ)^n := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le L 1) n
  have b : 0<(L:ℝ) := by exact_mod_cast (by decide : 0<L)
  have c : (↑(N/L^n):ℝ)*(L:ℝ)^n≤N := by exact_mod_cast Nat.div_mul_le_self N (L^n)
  have k := mul_le_mul_of_nonneg_left c (pow_nonneg dentro.1 n)
  have e : tasa^n*(↑(N/L^n):ℝ)*(L:ℝ)^n=(↑(L-1:ℕ):ℝ)^n*(↑(N/L^n):ℝ) := by
    rw [mul_right_comm,tasa,div_pow,div_mul_cancel₀ _ (by positivity)]
  rw [←mul_assoc,e] at k
  linarith only [u,m,k]

end CodexBPocosGrupos
#print axioms CodexBPocosGrupos.finita
#print axioms CodexBPocosGrupos.real
