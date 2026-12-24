import CodexBAvocetasLosDosPasosGanados

/- Codex B · R1080 · Avocetas. Las copias de 13 necesitan el plazo completo. En las otras raíces falta un paso para la reunión de las ramas uno y tres si se pretende adelantar tres pasos. -/
namespace CodexBAvocetasLosRelojesQueFaltan
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)
open CodexBAvocetasElAdelantoDelSegundoPar (Visita extiende columnas)
open CodexBAvocetasCertificado (Cuatro)
open CodexBAvocetasRecortarLosCuatroRelojes (corta vuelve exacto)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasLaFirmaDelSufijo (partes)
set_option maxHeartbeats 2600000
open CodexBAvocetasElCatalogoDelPlazoTemprano (igual)
open CodexBAvocetasLasVisitasDePesoUnoYDos (Opcion par)
open CodexBAvocetasSoloElRepartoCruzado (necesario)
open CodexBAvocetasCincoPasosDesdeVeinte (Veinte final basta desde)
open CodexBAvocetasLaDireccionDeUnSoloImpar (ecuacion forma)
open CodexBAvocetasTreceYCadaCuadrupleMasUno (raiz corto altura indice ley cuenta cabe da lista distinta)
open CodexBAvocetasLosDosPasosGanados (punto gana)

theorem inicial (r : ℕ) :
    ¬acierta (r+5) (numero 0 1 (altura r 0) (indice r 0))=true := by
  intro g
  obtain ⟨k,a,f⟩ := (lectura ..).mp g
  have l : altura r 0=r+6 := by unfold altura corto;omega
  have v : peso (altura r 0) (indice r 0)=2 := (final (da r 0)).1
  obtain ⟨_,_,_,s,_⟩ := necesario (cabe r 0).1 (cabe r 0).2 v.le (by omega) a f
  have h := s.2.2
  have b : ∀ p, iterar r (rama (altura r 0) (indice r 0) p)=13+64*p := by
    intro p
    rw [rama,l,indice,raiz,pow_add,mul_assoc,←mul_add,(ceros ..).1]
    rfl
  rw [Nat.add_sub_cancel,sumar,b,b] at h
  revert h
  decide +kernel

theorem siguientes (r k : ℕ) :
    ¬acierta (corto r k+4) (numero 0 1 (altura r (k+1)) (indice r (k+1)))=true := by
  intro g
  obtain ⟨j,a,f⟩ := (lectura ..).mp g
  have l : corto r k+4≤altura r (k+1) := by unfold altura corto;omega
  have v : peso (altura r (k+1)) (indice r (k+1))=2 := (final (da r (k+1))).1
  obtain ⟨_,_,_,_,s⟩ := necesario (cabe r _).1 (cabe r _).2 v.le l a f
  have h := s.2.2
  rw [show corto r k+4-3=corto r k+1 by omega,sumar,sumar,punto,punto] at h
  revert h
  decide +kernel

end CodexBAvocetasLosRelojesQueFaltan
#print axioms CodexBAvocetasLosRelojesQueFaltan.inicial
#print axioms CodexBAvocetasLosRelojesQueFaltan.siguientes
