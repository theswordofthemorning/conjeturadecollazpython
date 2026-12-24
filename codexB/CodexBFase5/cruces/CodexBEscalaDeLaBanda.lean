import CodexBOchoEtiquetasEnLaBanda
import CodexBCocientesDensos

/- Codex B · R293. Un número fijo de pesos, todos múltiplos de 8,
   permite ajustar un cociente arbitrario ≥1 hasta un error
   multiplicativo dado. La etiqueta queda libre en el peso. -/
namespace CodexBEscalaDeLaBanda
open CodexBCocientesDensos (denso)
open CodexBDenominadorDelDibujo (distintos)
set_option maxHeartbeats 2600000

theorem cerca {r : ℝ} (c : 1<r) :
    ∃ a b : ℕ, 1<(2:ℝ)^a/(3:ℝ)^(8*b) ∧ (2:ℝ)^a/(3:ℝ)^(8*b)<r := by
  have v : ∀ i j : ℕ, 0 < i → (2:ℝ)^i≠((3:ℝ)^8)^j := by
    intro i j p
    rw [←pow_mul]
    exact_mod_cast distintos p (8*j)
  obtain ⟨a,b,l,u⟩ := denso (by norm_num) (by norm_num) v (by norm_num : (0:ℝ)<1) c
  rw [←pow_mul] at l u
  exact ⟨a,b,l,u⟩

theorem real {r : ℝ} (c : 1<r) : ∃ D : ℕ, ∀ y : ℝ, 1≤y →
    ∃ s b : ℕ, b≤D ∧ y<(2:ℝ)^s/3^(8*b) ∧ (2:ℝ)^s/3^(8*b)<r*y := by
  obtain ⟨a,m,u,v⟩ := cerca c
  let z := (2:ℝ)^a/3^(8*m)
  have l : 1<z := u
  have f : z<r := v
  obtain ⟨h,_,q⟩ := exists_nat_pow_near (by norm_num : (1:ℝ)≤2) l
  refine ⟨m*(h+1),?_⟩
  intro y p
  obtain ⟨i,t,w⟩ := exists_nat_pow_near p (by norm_num : (1:ℝ)<2)
  have k : 1≤y/2^i := (one_le_div (by positivity)).mpr t
  have g : y/2^i<2 := (div_lt_iff₀ (by positivity)).mpr (by rw [←pow_succ'];exact w)
  obtain ⟨n,b,e⟩ := exists_nat_pow_near k l
  have d : n<h+1 := (pow_lt_pow_iff_right₀ l).mp (b.trans_lt (g.trans q))
  refine ⟨i+a*(n+1),m*(n+1),Nat.mul_le_mul_left _ (by omega),?_⟩
  have j : (2:ℝ)^(i+a*(n+1))/3^(8*(m*(n+1)))=z^(n+1)*2^i := by
    unfold z
    rw [pow_add,pow_mul,←mul_assoc 8 m,pow_mul (3:ℝ),div_pow]
    ring
  rw [j]
  refine ⟨(div_lt_iff₀ (by positivity)).mp e,?_⟩
  rw [pow_succ',mul_assoc]
  have y0 : 0<y := by linarith
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp b)
    (by linarith : 0≤z)).trans_lt (mul_lt_mul_of_pos_right f y0)

theorem escala (m : ℕ) : ∃ D : ℕ, ∀ P Q : ℕ, 0<P → P≤Q →
    ∃ s b : ℕ, b≤D ∧ 3^(8*b)*Q<2^s*P ∧
      (m+1)*(2^s*P)<(m+2)*(3^(8*b)*Q) := by
  have r : (1:ℝ)<((m:ℝ)+2)/(m+1) := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨D,h⟩ := real r
  refine ⟨D,?_⟩
  intro P Q p q
  have k : 0<(P:ℝ) := by exact_mod_cast p
  obtain ⟨s,b,u,t,e⟩ := h ((Q:ℝ)/P) ((one_le_div k).mpr (by exact_mod_cast q))
  refine ⟨s,b,u,?_,?_⟩
  · have v := (div_lt_div_iff₀ k (by positivity)).mp t
    rw [mul_comm (Q:ℝ)] at v
    exact_mod_cast v
  rw [div_mul_div_comm] at e
  have v := (div_lt_div_iff₀ (by positivity) (by positivity)).mp e
  rw [mul_left_comm, mul_assoc ((m:ℝ)+2), mul_comm (Q:ℝ)] at v
  exact_mod_cast v

end CodexBEscalaDeLaBanda
#print axioms CodexBEscalaDeLaBanda.cerca
#print axioms CodexBEscalaDeLaBanda.real
#print axioms CodexBEscalaDeLaBanda.escala

