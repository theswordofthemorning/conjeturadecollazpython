import CodexBAvocetasTreceYCadaCuadrupleMasUno

/- Codex B · R1079 · Avocetas. Desde la segunda raíz, dos pasos antes del corte las ramas llegan a 8, 44, 80 y 116. El reparto cruzado ya funciona en ese instante. -/
namespace CodexBAvocetasLosDosPasosGanados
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

theorem a_ochenta (r k : ℕ) :
    let t:=corto r k
    peso t (indice r (k+1))=1 ∧ iterar t (indice r (k+1))=80 := by
  apply (ecuacion ..).mpr
  refine ⟨r,by unfold corto;omega,?_⟩
  have p := cuenta r (k+1)
  rw [show corto r (k+1)=corto r k+2 by unfold corto;omega,pow_add] at p
  omega

theorem punto (r k : ℕ) (p : ℕ) :
    iterar (corto r k) (rama (altura r (k+1)) (indice r (k+1)) p)=80+384*p := by
  rw [cuatro (by unfold altura corto;omega : corto r k≤altura r (k+1)),paso,
    (a_ochenta r k).1,(a_ochenta r k).2,show altura r (k+1)-corto r k=7 by unfold altura corto;omega]
  rfl

theorem gana (r k : ℕ) :
    Juntas 1 (corto r k+5) (numero 0 1 (altura r (k+1)) (indice r (k+1))) := by
  rw [igual]
  let t := corto r k
  refine ⟨⟨t,by omega,t+5,by omega,?_⟩,⟨t+2,by omega,t+5,by omega,?_⟩⟩
  · unfold t
    rw [sumar,punto,punto]
    decide +kernel
  unfold t
  rw [sumar,sumar,punto,punto]
  decide +kernel

end CodexBAvocetasLosDosPasosGanados
#print axioms CodexBAvocetasLosDosPasosGanados.a_ochenta
#print axioms CodexBAvocetasLosDosPasosGanados.punto
#print axioms CodexBAvocetasLosDosPasosGanados.gana
