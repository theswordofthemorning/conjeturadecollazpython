import CodexBMediasReloj
import CodexBAlternancia

/- Codex B · Igualdad asintótica de los restos de un reloj periódico.
   Si el soporte total tiene densidad μ, cada casilla tiene densidad
   μ/m en toda progresión fija. -/
namespace CodexBRepartoReloj
open CodexBMediaProgresion CodexBDensidadGao CodexBMediasReloj
open CodexBPromedioSigno (media)
open Auditoria.Arbol (acum)
open Filter Topology Finset
noncomputable section
variable {F : ℕ → ℕ → ℝ} {c m : ℕ} {f : ℕ → ℝ} {μ : ℝ}

theorem siguiente (h : Reloj c F) (l : 0<m) (p : Periodo m F) (i : ℕ) :
    Proximas (media (F i)) (media (F (i+1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,v⟩ := exists_nat_gt (6/ε)
  have g : 0<(k:ℝ) := lt_trans (by positivity) v
  have y : 0<k := by exact_mod_cast g
  obtain ⟨a,b,s,t,w,e,q⟩ := CodexBEscalasPeriodo.aproxima y l
  have x : Proximas (fun n=>media (F i) (a^m*n)) (media (F i)) := escala h l p s i
  have r : Proximas (fun n=>media (F i) (2*b^m*n)) (media (F (i+1))) := by
    simp only [Nat.mul_assoc]
    exact ((dos h i).escala (by positivity : 0<b^m)).trans (escala h l p t (i+1))
  have j : 2/(k:ℝ)<ε/3 := by
    rw [div_lt_iff₀ g]
    linarith only [(div_lt_iff₀ he).mp v]
  have z : 0<ε/3 := by positivity
  have u (n : ℕ) : |F i n|≤1 := by rw [abs_of_nonneg (h.acotado i n).1];exact (h.acotado i n).2
  unfold Proximas at x r
  filter_upwards [Metric.tendsto_nhds.mp x _ z,Metric.tendsto_nhds.mp r _ z,
    eventually_ge_atTop 1] with n h1 h2 hn
  rw [Real.dist_eq,sub_zero] at h1 h2 ⊢
  have d := (CodexBAlternancia.estrecha u y (by positivity) e q n hn).trans_lt j
  have u1 := abs_lt.mp h1
  have u2 := abs_lt.mp h2
  have u3 := abs_lt.mp d
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem iguales (h : Reloj c F) (l : 0<m) (p : Periodo m F) (i j : ℕ) :
    Proximas (media (F i)) (media (F j)) := by
  have u (a : ℕ) : Proximas (media (F 0)) (media (F a)) := by
    induction a with
    | zero => exact Proximas.refl _
    | succ k ih => exact ih.trans (siguiente h l p k)
  exact (u i).sim.trans (u j)

theorem suma (d : ∀ n, ∑ j ∈ range m, F j n=f n) (n : ℕ) :
    ∑ j ∈ range m, media (F j) n=media f n := by
  unfold media acum
  rw [←sum_div,sum_comm]
  simp only [d]

theorem uniforme (h : Reloj c F) (l : 0<m) (p : Periodo m F)
    (d : ∀ n, ∑ j ∈ range m, F j n=f n) (v : Tendsto (media f) atTop (𝓝 μ)) (i : ℕ) :
    Tendsto (media (F i)) atTop (𝓝 (μ/m)) := by
  have a : Tendsto (fun n=>∑ j ∈ range m, (media (F i) n-media (F j) n))
      atTop (𝓝 (∑ _j ∈ range m, (0:ℝ))) :=
    tendsto_finsetSum _ (fun j _=>iguales h l p i j)
  simp only [sum_const_zero,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,suma d] at a
  have u := (a.add v).div_const (m:ℝ)
  have t : (m:ℝ)≠0 := by exact_mod_cast l.ne'
  simpa only [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ t] using u

theorem progresiones (h : Reloj c F) (l : 0<m) (p : Periodo m F)
    (d : ∀ n, ∑ j ∈ range m, F j n=f n) (v : Tendsto (media f) atTop (𝓝 μ))
    (i r u : ℕ) (k : 0<u) :
    Tendsto (media (fun n=>F i (r+u*n))) atTop (𝓝 (μ/m)) :=
  progresion (regular h i) (uniforme h l p d v i) r u k

end
end CodexBRepartoReloj
#print axioms CodexBRepartoReloj.siguiente
#print axioms CodexBRepartoReloj.iguales
#print axioms CodexBRepartoReloj.uniforme
#print axioms CodexBRepartoReloj.progresiones
