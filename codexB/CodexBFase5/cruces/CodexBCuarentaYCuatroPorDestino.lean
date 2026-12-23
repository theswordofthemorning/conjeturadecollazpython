import CodexBHendidura44
import CodexBClaseComun
import CodexBMezclaPeriodica

/- Codex B · El paso de 44 a 45 visto desde cualquier clase de
   destino, incluida una eventual clase que no alcance 1. Este módulo
   usa la ley de encuentro de Banthia. El umbral exacto y la separación
   de una subfamilia entera se prueban sin esta importación. -/
namespace CodexBCuarentaYCuatroPorDestino
open Filter Topology Finset
open CodexBClaseComun (positiva Clase)
open CodexBDiscrepancia (sobre)
open CodexBMediaComun (Comun media)
open CodexBMezclaPeriodica (restringe)
open CodexBPeriodicas (cuenta)
open CodexBHendidura44 (rama separa viaja)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBRedDePlazo (grupo)
open CodexBUmbralExacto (identidad)
open scoped Classical
variable {r u z : ℕ}

def en (z n : ℕ) := grupo 45 (rama n) z

theorem proporcion (p : viajero z) :
    ∃ μ, 0<μ ∧ Comun (Clase z) μ ∧ Comun (en z) μ := by
  obtain ⟨μ,c,l⟩ := positiva ((show 0<27 by decide).trans_le (grande p))
  refine ⟨μ,l,c,?_⟩
  have f : en z=sobre (Clase z) 1889806600921947 (2^60*3^31) := by
    funext n
    apply propext
    rw [en,identidad (viaja n) p,sobre,Clase,
      show rama n=1889806600921947+2^60*3^31*n by unfold rama CodexBArranque.P;ring]
  rw [f]
  exact restringe c _ (by decide)

theorem muchas (p : viajero z) : ∃ ε:ℝ, 0<ε ∧ ∀ r u : ℕ, 0<u →
    ∀ᶠ N : ℕ in atTop, ∃ s : Finset ℕ, ε*N < s.card ∧
      (∀ n∈s, n<N ∧ grupo 45 (rama (r+u*n)) z) ∧
      ∀ i∈s, ∀ j∈s, grupo 44 (rama (r+u*i)) (rama (r+u*j)) → i=j := by
  obtain ⟨μ,l,_,c⟩ := proporcion p
  refine ⟨μ/2,by positivity,fun r u g=>?_⟩
  filter_upwards [(c r u g).eventually (lt_mem_nhds (show μ/2<μ by linarith)),
    eventually_gt_atTop 0] with N h b
  have d : μ/2 < media (sobre (en z) r u) N := h
  refine ⟨(range N).filter (sobre (en z) r u),(lt_div_iff₀ (by positivity : 0<(N:ℝ))).mp d,
    fun n a=>⟨mem_range.mp (mem_filter.mp a).1,(mem_filter.mp a).2⟩,?_⟩
  intro i _ j _ e
  exact Nat.eq_of_mul_eq_mul_left g (Nat.add_left_cancel ((separa le_rfl).mp e))

end CodexBCuarentaYCuatroPorDestino
#print axioms CodexBCuarentaYCuatroPorDestino.proporcion
#print axioms CodexBCuarentaYCuatroPorDestino.muchas
