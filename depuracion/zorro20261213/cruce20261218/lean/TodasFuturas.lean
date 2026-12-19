import ProbabilidadFutura

/-!
  El módulo, el comienzo y la consulta sobre el mínimo visitado
  pueden elegirse juntos, dentro del intervalo certificado.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}

theorem menos {s : Muestra} (h : ∀ x, F x → G x) : tasa F s ≤ tasa G s := by
  unfold tasa mide proportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h _ (mem_filter.mp hi).2⟩

theorem variacion (he : 0<ε) :
    ∀ᶠ s in muestras, ∀ F : ℕ → Prop, |tasa (fun x => F (minimo x)) s - prob F| < ε := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(ε/2)) (by norm_num : (1:ℝ)<2)
  have ht : 1/(2:ℝ)^k < ε/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity : 0<ε/2)).mp hk
  let U := range (Auditoria.altura k)
  have junta (V : Finset (Finset ℕ)) : ∀ᶠ s in muestras, ∀ A∈V,
      (∑ b∈A,peso b) - ε/2 < tasa (fun x => minimo x∈A) s := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert A V _ ih =>
      have hh := (uniforme.mp (moviles A)).eventually (lt_mem_nhds
        (sub_lt_self _ (half_pos he)))
      filter_upwards [ih,hh] with s hs h B hB
      rcases mem_insert.mp hB with hv|hv
      · rwa [hv]
      exact hs B hv
  filter_upwards [junta U.powerset,Longitud.longitud] with s hs hp
  have bajo (G : ℕ → Prop) : prob G - ε < tasa (fun x => G (minimo x)) s := by
    have hh := hs (U.filter G) (mem_powerset.mpr (filter_subset _ _))
    have hq : 1-(∑ b∈U,peso b)<ε/2 := (excedente k).trans_lt ht
    exact lt_of_lt_of_le (by linarith only [hh,hq,diferencia G U] :
        prob G-ε < tasa (fun x => minimo x∈U.filter G) s)
      (menos fun _ hx => (mem_filter.mp hx).2)
  intro F
  have hg := bajo (fun b => ¬F b)
  have hh : tasa (fun x => ¬F (minimo x)) s = 1 - tasa (fun x => F (minimo x)) s :=
    Seleccion.complemento (fun i => F (minimo (s.valor i))) hp
  rw [abs_sub_lt_iff]
  constructor <;> linarith only [hg,hh,bajo F,complemento F]

theorem todas (F : ℕ → Prop) : Todas (fun x => F (minimo x)) (prob F) := by
  rw [Longitud.uniforme,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [variacion he] with s hs
  rw [Real.dist_eq]
  exact hs F

theorem densidad (F : ℕ → Prop) : CommonDensity (fun x => F (minimo x)) (prob F) := by
  intro M b hM
  have h : Subpotencia (fun _ => M) (fun _ => b) := by
    intro L hL
    filter_upwards [(crecen hL).eventually (eventually_ge_atTop (max M b))] with n hn
    have ht := hn.trans Nat.lt_two_pow_self.le
    exact ⟨hM,(le_max_left ..).trans ht,(le_max_right ..).trans ht⟩
  exact (todas F).limite h

#print axioms variacion
#print axioms todas
#print axioms densidad
end
end Futuro
