import CodexBPrimitivaComun

/- Codex B · Forma simultánea con extremos 8, 9, 12. Los dos
   cocientes 9/8 y 12/9 permiten separar log 2 y log 3.
   Los coeficientes en potencias de -x y -72/x son naturales. -/
namespace CodexBTresExtremos
open CodexBFormasSimultaneas
noncomputable section
def P (x : ℝ) := (x-8)^2*(9-x)^3*(12-x)^4*(x-10)
def f (x : ℝ) := P x/x^5
def G (m : ℕ) (x : ℝ) := (9-x)*(f x)^(2*m)
def grado (m : ℕ) := 1+5*(2*m)
set_option maxHeartbeats 2600000

theorem base : Forma 5 f := by
  refine .igual (.mas (.mas (.mas (.mas (.mas (.mas (.mas (.mas (.mas (.mas (.vez 5 (.der (show 5≤5 by decide)))
    (.vez 366 (.der (show 4≤5 by decide))))
    (.vez 12021 (.der (show 3≤5 by decide))))
    (.vez 233284 (.der (show 2≤5 by decide))))
    (.vez 2962248 (.der (show 1≤5 by decide))))
    (.vez 25716960 (.izq (show 0≤5 by decide))))
    (.vez 2147034 (.izq (show 1≤5 by decide))))
    (.vez 122551 (.izq (show 2≤5 by decide))))
    (.vez 4577 (.izq (show 3≤5 by decide))))
    (.vez 101 (.izq (show 4≤5 by decide))))
    (.vez 1 (.izq (show 5≤5 by decide)))) ?_
  intro x h
  unfold a b f P
  push_cast
  field_simp
  ring

theorem forma (m : ℕ) : Forma (grado m) (G m) := by
  have t : Forma 1 (fun x=>9-x) := by
    refine .igual (.mas (.vez 9 (.izq (show 0≤1 by decide))) (.izq le_rfl)) ?_
    intro x _
    rw [a,a];push_cast;ring
  exact producto t (potencia base _)

theorem signo {x : ℝ} (l : 8<x) (h : x<9) : f x≠0 := by
  have v : 0<x-8 := by linarith
  have t : 0<9-x := by linarith
  have y : 0<12-x := by linarith
  have z : x-10≠0 := by linarith
  have p : 0<x := by linarith
  unfold f P
  exact div_ne_zero (mul_ne_zero (by positivity) z) (by positivity)

theorem izquierda (m : ℕ) {x : ℝ} (l : 8<x) (h : x<9) : 0<G m x :=
  mul_pos (by linarith) (by rw [pow_mul];exact pow_pos (sq_pos_of_ne_zero (signo l h)) _)

theorem derecha (m : ℕ) {x : ℝ} (l : 9<x) : G m x≤0 :=
  mul_nonpos_of_nonpos_of_nonneg (by linarith) (by rw [pow_mul];positivity)

theorem uno : f (-1)=25447851000 := by norm_num [f,P]

end
end CodexBTresExtremos
#print axioms CodexBTresExtremos.base
#print axioms CodexBTresExtremos.forma
#print axioms CodexBTresExtremos.izquierda
#print axioms CodexBTresExtremos.derecha
#print axioms CodexBTresExtremos.uno
