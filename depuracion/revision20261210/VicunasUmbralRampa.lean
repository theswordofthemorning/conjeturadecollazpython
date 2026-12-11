import VicunasMenores
import Mathlib.Tactic.NormNum

namespace VicunasUmbralRampa

/-- La pérdida inversa es positiva y crece a lo sumo en las duplicaciones. -/
def perdida : List Bool → ℚ
  | [] => 1
  | true :: w => (2*perdida w + 1)/3
  | false :: w => 2*perdida w

def techo : List Bool → ℚ
  | [] => 1
  | true :: w => techo w
  | false :: w => 2*techo w

theorem cotas (w : List Bool) : 0 < perdida w ∧ perdida w ≤ techo w ∧ 1 ≤ techo w := by
  induction w with
  | nil => norm_num [perdida, techo]
  | cons b w ih =>
    obtain ⟨hp, hc, ht⟩ := ih
    cases b <;> simp only [perdida, techo] <;> constructor
    all_goals first | linarith | constructor <;> linarith

theorem supera (R K x c : ℚ) (h : (R-K)*(x+1) ≥ c) :
    K*x+K ≤ R*(x+1)-c := by linarith only [h]

theorem inferior (R K x c : ℚ) (hc : 0 < c) (h : (K-R)*(x+1) ≥ K) :
    R*(x+1)-c < K*x := by linarith only [hc, h]

end VicunasUmbralRampa

#print axioms VicunasUmbralRampa.cotas
#print axioms VicunasUmbralRampa.supera
#print axioms VicunasUmbralRampa.inferior
