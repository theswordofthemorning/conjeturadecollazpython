import CodexBMismaSalida

/- Codex B · Pasar de la suma con pesos 1/(b+1) a la media
   ordinaria sobre los techos enteros. Se cuentan todas las parejas. -/
namespace CodexBMediaDesfase
open Filter Topology Finset CodexBTechosSimultaneos CodexBCostoConjunto
open CodexBPermanentePrecio CodexBMismaSalida CodexBParejaFranja CodexBComponente
variable {S : ℕ → Prop} {f : ℕ → ℝ} {m v : ℕ}

theorem media (p : ∀ i, 0≤f i) (s : Summable (fun i=>f i/(i+1:ℝ))) :
    Tendsto (fun n : ℕ=>(∑ i∈range n, f i)/n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x h=>Eventually.of_forall (fun i=>
    h.trans_le (div_nonneg (sum_nonneg (fun _ _=>p _)) (Nat.cast_nonneg _))),?_⟩
  intro ε h
  let g (i : ℕ) := f i/(i+1:ℝ)
  let C := ∑' i, g i
  have a : Summable g := s
  have w : ∀ᶠ k in atTop, C-ε/2<∑ i∈range k, g i :=
    (tendsto_order.mp a.tendsto_sum_tsum_nat).1 _ (by unfold C;linarith)
  obtain ⟨k,u⟩ := w.exists
  have t : Tendsto (fun n : ℕ=>(∑ i∈range k, f i)/n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1,
    (tendsto_order.mp t).2 (ε/2) (by linarith)] with n l b r
  have z : 0<(n:ℝ) := by positivity
  have y : (∑ i∈Ico k n, g i)<ε/2 := by
    have q : (∑ i∈range n, g i)≤C :=
      a.sum_le_tsum _ (fun i _=>div_nonneg (p i) (by positivity))
    rw [←sum_range_add_sum_Ico _ l] at q
    linarith only [q,u]
  have e : (∑ i∈Ico k n, f i)/n≤∑ i∈Ico k n, g i := by
    rw [div_eq_mul_inv,sum_mul]
    simp only [←div_eq_mul_inv]
    refine sum_le_sum (fun i d=>div_le_div_of_nonneg_left (p i) (by positivity) ?_)
    exact_mod_cast (mem_Ico.mp d).2
  rw [←sum_range_add_sum_Ico _ l,add_div]
  linarith only [r,e,y]

theorem muchas (p : Separados S) :
    Tendsto (fun n : ℕ=>(∑ b∈range n, (errores S b:ℝ))/n) atTop (𝓝 0) :=
  media (fun _=>by positivity) (suma p).1

open Classical in
noncomputable def cuenta (P : ℕ → Prop) (n : ℕ) := ((range n).filter P).card

open Classical in
theorem escasas (p : Separados S) :
    Tendsto (fun n : ℕ=>(cuenta (Excepcion S) n:ℝ)/n) atTop (𝓝 0) := by
  let f (b : ℕ) : ℝ := if Excepcion S b then 1 else 0
  have t (b : ℕ) : 0≤f b := by unfold f;split <;> norm_num
  have q (b : ℕ) : f b≤errores S b := by
    unfold f
    split
    · next h => exact_mod_cast evento.mp h
    exact Nat.cast_nonneg _
  have g := media t ((suma p).1.of_nonneg_of_le (fun i=>div_nonneg (t i) (by positivity))
    (fun i=>div_le_div_of_nonneg_right (q i) (by positivity)))
  simpa only [f,cuenta,sum_boole] using g

theorem uniforme :
    ∃ E : ℕ → Prop, Tendsto (fun n : ℕ=>(cuenta E n:ℝ)/n) atTop (𝓝 0) ∧
      ∀ b, ¬E b → ∀ m v, Par m v → (Buena b m v ↔ Une b m v) :=
  ⟨Excepcion Permanente,escasas separados,todas.2⟩

end CodexBMediaDesfase

#print axioms CodexBMediaDesfase.media
#print axioms CodexBMediaDesfase.muchas
#print axioms CodexBMediaDesfase.escasas
#print axioms CodexBMediaDesfase.uniforme
