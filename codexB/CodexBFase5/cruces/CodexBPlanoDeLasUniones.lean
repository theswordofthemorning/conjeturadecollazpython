import CodexBUnionesSinSello
import CodexBCincoCopias

/- Codex B · R181. Una vez elegidos los 6800 padres, basta
   el módulo de los padres para señalar todas las posiciones
   de las uniones. Distinguir al viajero es otra pregunta. -/
namespace CodexBPlanoDeLasUniones
open Salidas (T)
open CodexBEncuentroDieciseis (viajero en)
open CodexBTodasLasUniones (Union Sitio imagen)
open CodexBCincoCopias (Valida cambia)
attribute [local irreducible] T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x w y z : ℕ}
set_option maxHeartbeats 1500000

theorem tipifica (p : viajero w) (r : ¬Sitio (T w)) :
    T w%9=5 ∧ (2*T w-1)/3=w := by
  have a := CodexBNudoDeV.cuatro (en p)
  unfold Sitio at r
  rw [T,ite_eq_right (by omega)] at r ⊢
  omega

theorem mapa : Union z ↔
    Sitio z ∨ (viajero z ∧ z%3≠0) ∨ (z%9=5 ∧ viajero ((2*z-1)/3)) := by
  rw [imagen]
  constructor
  · rintro (u|f|⟨w,p,rfl⟩)
    · exact .inl u
    · exact .inr (.inl f)
    by_cases a : Sitio (T w)
    · exact .inl a
    obtain ⟨h,e⟩ := tipifica p a
    exact .inr (.inr ⟨h,e.symm ▸ p⟩)
  rintro (u|f|⟨a,p⟩)
  · exact .inl u
  · exact .inr (.inl f)
  exact .inr (.inr ⟨_,p,by rw [T,ite_eq_right (by omega)];omega⟩)

theorem tercera (p : viajero ((2*x-1)/3)) (e : x%589824=y%589824) (a : x%9=5) :
    viajero ((2*y-1)/3) := by
  have b : ((2*x-1)/3)%65536=((2*y-1)/3)%65536 := by omega
  exact (cambia (en p) b (by unfold Valida;omega)).1

theorem lleva (e : x%589824=y%589824) (p : Union x) : Union y := by
  rw [mapa] at p ⊢
  rcases p with t|⟨h,r⟩|⟨a,q⟩
  · exact .inl (by unfold Sitio at t ⊢;omega)
  · exact .inr (.inl ⟨by rwa [viajero,←e],by omega⟩)
  exact .inr (.inr ⟨by omega,tercera q e a⟩)

theorem decide_sitio (e : x%589824=y%589824) : Union x ↔ Union y :=
  ⟨lleva e,lleva e.symm⟩

theorem periodo (z : ℕ) : Union (z+589824) ↔ Union z :=
  decide_sitio (by omega)

end CodexBPlanoDeLasUniones
#print axioms CodexBPlanoDeLasUniones.tipifica
#print axioms CodexBPlanoDeLasUniones.mapa
#print axioms CodexBPlanoDeLasUniones.tercera
#print axioms CodexBPlanoDeLasUniones.decide_sitio
#print axioms CodexBPlanoDeLasUniones.periodo
