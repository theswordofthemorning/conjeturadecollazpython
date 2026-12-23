import CodexBGeneracionSigno
import CodexBSumaSincrona

/- Codex B · El signo diferencia las dos fases del ciclo 1 ↔ 2 de T.
   Fuera de la clase del 1 queda en cero. No se supone convergencia. -/
namespace CodexBFaseRaiz
open Salidas CodexBSincronia CodexBSumaSincrona CodexBAlternancia
open IgualdadIdentitaria
open scoped Classical
noncomputable section
variable {x y z : ℕ}

def fase (n : ℕ) : ℝ := if Coinciden n 1 then 1 else if Coinciden n 2 then -1 else 0

theorem sim (h : Coinciden x y) : Coinciden y x := by
  obtain ⟨i,a⟩ := h
  exact ⟨i,a.symm⟩

theorem trans (h : Coinciden x y) (g : Coinciden y z) : Coinciden x z := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  exact ⟨max i j,(posterior a (le_max_left _ _)).trans (posterior b (le_max_right _ _))⟩

theorem distintas (h : Coinciden x 1) (g : Coinciden x 2) : False := by
  obtain ⟨i,e⟩ := trans (sim h) g
  rcases paridad i with t|t <;> omega

theorem avanza : Coinciden (T x) (T y) ↔ Coinciden x y := by
  constructor
  · rintro ⟨i,a⟩
    exact ⟨i+1,a⟩
  rintro ⟨i,a⟩
  exact ⟨i,(show iterar (i+1) x=iterar (i+1) y from posterior a (Nat.le_succ i))⟩

theorem reloj (h : Coinciden x y) : fase x=fase y := by
  have f (i : ℕ) : Coinciden x i ↔ Coinciden y i := ⟨trans (sim h),trans h⟩
  simp only [fase,f]

theorem unidad (h : Identicos x 1) : |fase x|=1 := by
  rcases unidos.mp h with a|b
  · simp [fase,a]
  simp [fase,b,show ¬Coinciden x 1 from fun a=>distintas a b]

theorem limite (i : ℕ) : |fase i|≤1 := by
  unfold fase
  split_ifs <;> simp

theorem origen (h : Identicos x 1) (e : fase x=fase y) : Coinciden x y := by
  rcases unidos.mp h with a|a
  · by_cases t : Coinciden y 1
    · exact trans a (sim t)
    simp only [fase,ite_eq_left a,ite_eq_right t] at e
    split at e <;> norm_num at e
  by_cases t : Coinciden y 2
  · exact trans a (sim t)
  simp only [fase,ite_eq_left a,ite_eq_right t,ite_eq_right (show ¬Coinciden x 1 from fun h=>distintas h a)] at e
  split at e <;> norm_num at e

theorem siguiente (n : ℕ) : fase (T n)= -fase n := by
  have a : Coinciden (T n) 1 ↔ Coinciden n 2 := avanza (y:=2)
  have b : Coinciden (T n) 2 ↔ Coinciden n 1 := avanza (y:=1)
  simp only [fase,a,b]
  by_cases i : Coinciden n 1
  · simp [i,show ¬Coinciden n 2 from distintas i]
  by_cases j : Coinciden n 2 <;> simp [i,j]

theorem alterna : Alterna fase := by
  constructor
  · intro n
    have e := siguiente (2*n)
    rw [show T (2*n)=n by unfold T;split <;> omega] at e
    linarith only [e]
  intro n
  rw [←siguiente,show T (2*n+1)=3*n+2 by unfold T;split <;> omega]

theorem cambio (h : ∀ x, 0<x → Identicos x 1) : ¬CodexBPliegue.Cambios fase :=
  CodexBGeneracionSigno.infinitos alterna limite (fun _ p=>unidad (h _ p))

end
end CodexBFaseRaiz
#print axioms CodexBFaseRaiz.reloj
#print axioms CodexBFaseRaiz.origen
#print axioms CodexBFaseRaiz.alterna
#print axioms CodexBFaseRaiz.cambio
