import CodexBAvocetasMeseta

/- Codex B · R699 · Avocetas. La pareja 62 y 926 conserva el coste quince durante cuatro duplicaciones y luego paga exactamente r más once. -/
namespace CodexBAvocetasCuatroDuplicaciones
open Salidas (iterar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasCertificado (toca falta lectura sin_cita)
open CodexBAvocetasCorte (Primero)
open CodexBAvocetasPlazoDeCualquierCopia (proyecta alcanza)
attribute [local irreducible] Salidas.T Salidas.iterar

theorem quince : ¬Cita 14 62 926 := by rw [←lectura];decide +kernel
theorem once : falta 10 62 926=true := by decide +kernel
theorem adelanto : iterar 11 926=2^4*62 := by decide +kernel

theorem coste (r q : ℕ) : Cita q (2^r*62) (2^r*926) ↔ max 15 (r+11)≤q := by
  constructor
  · intro g
    have a : 14<q := lt_of_not_ge (fun l=>quince (amplia (proyecta g) l))
    have b : r+10<q := lt_of_not_ge (fun l=>sin_cita once r (amplia g l))
    omega
  intro t
  exact alcanza adelanto (by omega)

theorem exacto (r : ℕ) : Primero (max 15 (r+11)) (2^r*62) (2^r*926) :=
  ⟨(coste ..).mpr le_rfl,fun _ t g=>t.not_ge ((coste ..).mp g)⟩

end CodexBAvocetasCuatroDuplicaciones
#print axioms CodexBAvocetasCuatroDuplicaciones.quince
#print axioms CodexBAvocetasCuatroDuplicaciones.once
#print axioms CodexBAvocetasCuatroDuplicaciones.adelanto
#print axioms CodexBAvocetasCuatroDuplicaciones.coste
#print axioms CodexBAvocetasCuatroDuplicaciones.exacto
