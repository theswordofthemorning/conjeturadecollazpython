import CodexBRedDePlazo

/- Codex B · Dos controles para una ampliación. En la fecha 17
   aparecen dos mínimos locales en una componente. En la fecha 19
   puede perderse la inyectividad de la imagen. -/
namespace CodexBChoqueDiecisiete
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo
open QuinceMenos (pendientes)
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000
set_option Elab.async false

theorem tres : viajero 116731 ∧ viajero 27327 ∧ viajero 83103 := by
  unfold viajero
  decide +kernel

theorem primero : toca 17 116731 27327 :=
  ⟨tres.1,tres.2.1,0,by decide,9,by decide,by decide +kernel⟩

theorem segundo : toca 17 116731 83103 :=
  ⟨tres.1,tres.2.2,17,le_rfl,7,by decide,by decide +kernel⟩

theorem fecha : iterar 17 116731=473303 ∧ iterar 7 83103=473303 ∧
    iterar 9 27327=116731 := by decide +kernel

private theorem izquierdo : pendientes.all (compara 17 27327)=true := by decide +kernel
private theorem derecho : pendientes.all (compara 17 83103)=true := by decide +kernel

theorem rotura : localMin 17 83103 ∧ localMin 17 27327 ∧
    grupo 17 83103 27327 ∧ ¬minimo 17 83103 := by
  have g : grupo 17 83103 27327 :=
    .trans _ _ _ (.symm _ _ (.rel _ _ segundo)) (.rel _ _ primero)
  exact ⟨control (by decide) derecho,control (by decide) izquierdo,
    g,fun h=>absurd (h 27327 g) (by decide)⟩

theorem salto : (∀ x, minimo 16 x ↔ localMin 16 x) ∧
    ¬(∀ x, minimo 17 x ↔ localMin 17 x) :=
  ⟨fun _=>dieciseis,fun p=>rotura.2.2.2 ((p _).mpr rotura.1)⟩

theorem diecinueve : viajero 161439 ∧ viajero 4358887 ∧
    iterar 18 161439≠iterar 18 4358887 ∧
    iterar 19 161439=1472786 ∧ iterar 19 4358887=1472786 := by
  unfold viajero
  decide +kernel

end CodexBChoqueDiecisiete
#print axioms CodexBChoqueDiecisiete.fecha
#print axioms CodexBChoqueDiecisiete.rotura
#print axioms CodexBChoqueDiecisiete.salto
#print axioms CodexBChoqueDiecisiete.diecinueve
