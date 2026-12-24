import CodexBAvocetasLosRelojesQueFaltan

/- Codex B · R1081 · Avocetas. El plazo mínimo es la altura para las copias de 13 y dos menos para todas las otras. Hasta el corte sólo sirve el reparto 02 y 13. -/
namespace CodexBAvocetasLaPrimeraFechaDeCadaRaiz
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
open CodexBAvocetasLosRelojesQueFaltan (inicial siguientes)

def plazo (r k : ℕ) := if k=0 then r+6 else r+2*k+4

theorem plazo_altura (r k : ℕ) : plazo r k=altura r k-(if k=0 then 0 else 2) := by
  unfold plazo altura corto
  split <;> omega

theorem obtiene (r k : ℕ) : Juntas 1 (plazo r k) (numero 0 1 (altura r k) (indice r k)) := by
  cases k with
  | zero => exact basta (da r 0)
  | succ k =>
    rw [show plazo r (k+1)=corto r k+5 by simp [plazo,corto];omega]
    exact gana r k

theorem falla (r k : ℕ) :
    ¬acierta (plazo r k-1) (numero 0 1 (altura r k) (indice r k))=true := by
  cases k with
  | zero => exact inicial r
  | succ k =>
    rw [show plazo r (k+1)-1=corto r k+4 by simp [plazo,corto];omega]
    exact siguientes r k

theorem minimo (r k t : ℕ) :
    acierta t (numero 0 1 (altura r k) (indice r k))=true ↔ plazo r k≤t := by
  rw [lectura]
  constructor
  · rintro ⟨j,v,b,c⟩
    by_contra! l
    exact falla r k ((lectura ..).mpr ⟨j,v,amplia b (by omega),amplia c (by omega)⟩)
  intro v
  exact ⟨1,by decide,amplia (obtiene r k).1 v,amplia (obtiene r k).2 v⟩

theorem reparto (v : j<3) (u : t≤altura r k) :
    Juntas j t (numero 0 1 (altura r k) (indice r k)) ↔ j=1 ∧ plazo r k≤t := by
  constructor
  · intro g
    have w : peso (altura r k) (indice r k)=2 := (final (da r k)).1
    exact ⟨(necesario (cabe r k).1 (cabe r k).2 w.le u v g).2.2.1,
      (minimo ..).mp ((lectura ..).mpr ⟨j,v,g⟩)⟩
  rintro ⟨rfl,l⟩
  exact ⟨amplia (obtiene r k).1 l,amplia (obtiene r k).2 l⟩

end CodexBAvocetasLaPrimeraFechaDeCadaRaiz
#print axioms CodexBAvocetasLaPrimeraFechaDeCadaRaiz.plazo_altura
#print axioms CodexBAvocetasLaPrimeraFechaDeCadaRaiz.obtiene
#print axioms CodexBAvocetasLaPrimeraFechaDeCadaRaiz.falla
#print axioms CodexBAvocetasLaPrimeraFechaDeCadaRaiz.minimo
#print axioms CodexBAvocetasLaPrimeraFechaDeCadaRaiz.reparto
