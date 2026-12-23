import CodexBDensidadDeLosGrupos
import CodexBCuarentaYCuatroPorDestino

/- Codex B · A 45, en cualquier progresión fija de viajeros,
   la proporción límite del grupo de z es la de su clase global.
   A 44 la proporción límite es cero, en todos los casos. -/
namespace CodexBCambioDeDensidad
open Filter Topology
open CodexBDiscrepancia (sobre)
open CodexBMediaComun (Comun media)
open CodexBClaseComun (Clase positiva)
open CodexBRedDePlazo (grupo)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBUmbralExacto (umbral)
open CodexBMezclaPeriodica (restringe)
open CodexBDensidadDeLosGrupos (uno)
open CodexBArranque (Padre P)
attribute [local irreducible] QuinceMenos.pendientes
variable {a u z r : ℕ}

def lee (D z a u n : ℕ) := grupo D (a+u*n) z

theorem cambio (p : viajero z) :
    ∃ μ:ℝ, 0<μ ∧ Comun (Clase z) μ ∧ ∀ a u, 0<u →
    (∀ n, viajero (a+u*n)) → ∀ D, Comun (lee D z a u) (if D≤44 then 0 else μ) := by
  obtain ⟨μ,h,e⟩ := positiva ((by decide : 0<27).trans_le (grande p))
  refine ⟨μ,e,h,fun a u b f D=>?_⟩
  split_ifs with g
  · exact restringe (uno g z) a b
  have q : lee D z a u=sobre (Clase z) a u := by
    funext n
    exact propext (umbral.mpr (by omega : 45≤D) _ _ (f n) p)
  rw [q]
  exact restringe h a b

theorem todos (p : viajero z) :
    ∃ μ:ℝ, 0<μ ∧ Comun (Clase z) μ ∧ ∀ r, Padre r → ∀ D,
      Comun (fun n=>grupo D (P r n) z) (if D≤44 then 0 else μ) := by
  obtain ⟨μ,h,f,g⟩ := cambio p
  refine ⟨μ,h,f,fun r t=>g r 589824 (by decide) ?_⟩
  intro n
  change viajero (P r n)
  rw [viajero,(CodexBNudoDeV.dentro t n).2]
  exact t

end CodexBCambioDeDensidad
#print axioms CodexBCambioDeDensidad.cambio
#print axioms CodexBCambioDeDensidad.todos
