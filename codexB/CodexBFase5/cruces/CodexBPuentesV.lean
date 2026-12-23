import CodexBFronteraProgresion
import CodexBNueveCopias

/- Codex B · No hace falta acertar en cada índice. Basta un conjunto
   de posibles fallos que tenga coste armónico finito. -/
namespace CodexBPuentesV
open IgualdadIdentitaria CodexBOchoPasos CodexBFronteraClase CodexBFronteraProgresion
open CodexBPliegue Auditoria
open scoped Classical
noncomputable section
variable {m y : ℕ}

def coste (Q : ℕ → Prop) (q : ℕ) : ℝ := if Q q then 1/((q:ℝ)+1) else 0
def Salto (q : ℕ) : Prop := Identicos (B q) (A (q+1))

theorem fija (a : 0<m) (b : 0<y) (h : ¬Identicos m y) :
    ¬Casi (fun q=>marca m (B q)) (fun q=>marca m (A (q+1))) := by
  intro e
  have c : Casi (fun q=>marca m (A q)) (fun q=>marca m (B q)) :=
    Casi.exacta (fun i=>misma m (CodexBOchoPasos.une i))
  exact vecinos a b h (by decide : 0<384) 148 (c.cadena e)

theorem excepciones {E : ℕ → Prop} (l : Summable (coste E)) (v : ∀ q, ¬E q → Salto q) :
    Collatz := by
  intro x p
  by_contra h
  apply fija p (by decide : 0<1) (fun g=>h ((llega_a_1_iff x).mpr g))
  unfold Casi
  refine Summable.of_nonneg_of_le (fun _=>by positivity) ?_ l
  intro i
  unfold coste
  dsimp only
  split
  next t =>
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold marca
    split <;> split <;> norm_num
  next t =>
    rw [misma x (v i t)]
    simp

theorem equivalencia : Summable (coste (fun q=>¬Salto q)) ↔ Collatz := by
  constructor
  · exact fun s=>excepciones s (fun _ g=>not_not.mp g)
  intro c
  have u (q : ℕ) : Salto q := (CodexBNueveCopias.diagonal 0).mpr c q (by omega)
  unfold coste
  simp [u]

theorem sin_tope (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (N : ℕ) :
    ∃ q≥N, marca m (B q)≠marca m (A (q+1)) := by
  by_contra! g
  apply fija a b h
  unfold Casi
  apply (summable_zero (α:=ℝ) (β:=ℕ)).congr_atTop
  filter_upwards [Filter.eventually_ge_atTop N] with n l
  simp [g _ l]

end
end CodexBPuentesV
#print axioms CodexBPuentesV.fija
#print axioms CodexBPuentesV.excepciones
#print axioms CodexBPuentesV.equivalencia
#print axioms CodexBPuentesV.sin_tope
