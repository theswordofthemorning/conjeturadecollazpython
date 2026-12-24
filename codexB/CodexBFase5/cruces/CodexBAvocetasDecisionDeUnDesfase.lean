import CodexBAvocetasSoloResiduos

/- Codex B · R726 · Avocetas. Con dos prefijos y un desfase fijos, se prueban como máximo 6^n candidatos para decidir la existencia de pesos arbitrariamente altos. -/
namespace CodexBAvocetasDecisionDeUnDesfase
open CodexBAvocetasRestosDeUnaRecta (comienzo)
open CodexBAvocetasLaRectaDelEncuentro (modulo rango)
open CodexBAvocetasRuedaDelPeso (recorta)
open CodexBAvocetasCicloDelDesfase (Uno Altos equivalencia)
open CodexBAvocetasUnCandidato (Lee cambia)
open CodexBAvocetasSoloResiduos (examina busca_iff una)
open Finset

def algoritmo (n C M p q : ℕ) := (List.range (2^n)).any (examina n C M p q)

variable {n C M p q r : ℕ}

theorem individual (l : 0<n) (b : 3∣C) (M p q r : ℕ) :
    examina n C M p q r=true ↔ ∃ w≥comienzo n M, Lee n C M p q r (3^w) := by
  simp only [examina,busca_iff]
  constructor
  · rintro ⟨j,_,g⟩
    exact ⟨comienzo n M+j,by omega,(una l b (Nat.le_add_right ..) p q r).mp g⟩
  rintro ⟨w,h,g⟩
  obtain ⟨z,t,f,e⟩ := recorta (b:=comienzo n M) (rango l r).1 (rango l r).2
    (Nat.le_add_right ..) h
  have gz := cambia l b (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_right (by decide) t) e g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  exact ⟨j,by omega,(una l b t p q r).mpr gz⟩

theorem decide_uno (l : 0<n) (b : 3∣C) (M p q : ℕ) :
    algoritmo n C M p q=true ↔ Uno n C M p q := by
  simp only [algoritmo,List.any_eq_true,List.mem_range,individual l b]
  constructor
  · rintro ⟨_,_,w,u,y,t,_⟩
    exact ⟨w,u,y,t⟩
  rintro ⟨w,u,y,t⟩
  exact ⟨_,Nat.mod_lt (y+C*3^w*p) (by positivity),w,u,y,t,rfl⟩

theorem alto (l : 0<n) (b : 3∣C) (M p q : ℕ) :
    algoritmo n C M p q=true ↔ Altos n C M p q := by
  rw [decide_uno l b,equivalencia l b]

theorem coste (l : 0<n) : ∑ r ∈ range (2^n),modulo n r ≤ 6^n := by
  apply le_trans (Finset.sum_le_sum (g:=fun _=>3^n) (fun r _=>(rango l r).2))
  rw [sum_const,card_range,smul_eq_mul,←mul_pow]
  rfl

end CodexBAvocetasDecisionDeUnDesfase
#print axioms CodexBAvocetasDecisionDeUnDesfase.individual
#print axioms CodexBAvocetasDecisionDeUnDesfase.decide_uno
#print axioms CodexBAvocetasDecisionDeUnDesfase.alto
#print axioms CodexBAvocetasDecisionDeUnDesfase.coste
