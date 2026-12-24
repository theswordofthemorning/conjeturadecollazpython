import CodexBAvocetasLaDireccionDeUnSoloImpar

/- Codex B · R1078 · Avocetas. La lista completa hasta peso dos parte de 13 y aplica tantas veces como se quiera la regla cuatro por el índice más uno. Se permite además cualquier número de duplicaciones iniciales. -/
namespace CodexBAvocetasTreceYCadaCuadrupleMasUno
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

def raiz : ℕ → ℕ
  | 0 => 13
  | k+1 => 4*raiz k+1

def corto (r k : ℕ) := r+(2*k+1)
def altura (r k : ℕ) := corto r k+5
def indice (r k : ℕ) := 2^r*raiz k

theorem ley (k : ℕ) : 3*raiz k+1=2^(2*k+1)*20 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [raiz,show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
    omega

theorem cuenta (r k : ℕ) : 3*indice r k+2^r=2^corto r k*20 := by
  unfold indice corto
  rw [pow_add,mul_assoc,←ley]
  ring

theorem cabe (r k : ℕ) : 0 < indice r k ∧ indice r k<2^altura r k := by
  have h := cuenta r k
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show r≤corto r k by unfold corto;omega)
  have v : 0<(2:ℕ)^r := by positivity
  rw [altura,pow_add]
  omega

theorem da (r k : ℕ) : Veinte (corto r k) (indice r k) :=
  (ecuacion ..).mpr ⟨r,by unfold corto;omega,cuenta r k⟩

theorem lista (h : 0 < i) (b : i<2^d) :
    peso d i≤2 ∧ Temprana d i ↔ ∃ r k, d=altura r k ∧ i=indice r k := by
  rw [CodexBAvocetasCincoPasosDesdeVeinte.exacto h b]
  constructor
  · rintro ⟨t,rfl,g⟩
    obtain ⟨r,k,rfl,c⟩ := forma g
    have v := cuenta r k
    unfold corto at v
    exact ⟨r,k,rfl,by omega⟩
  rintro ⟨r,k,rfl,rfl⟩
  exact ⟨_,rfl,da r k⟩

theorem distinta (a : altura r k=altura s l) (e : indice r k=indice s l) :
    r=s ∧ k=l := by
  have u := cuenta r k
  have v := cuenta s l
  unfold altura at a
  rw [e,show corto r k=corto s l by omega] at u
  have f : r=s := Nat.pow_right_injective (by decide : 2≤2) (show 2^r=2^s by omega)
  unfold corto at a
  omega

end CodexBAvocetasTreceYCadaCuadrupleMasUno
#print axioms CodexBAvocetasTreceYCadaCuadrupleMasUno.ley
#print axioms CodexBAvocetasTreceYCadaCuadrupleMasUno.cuenta
#print axioms CodexBAvocetasTreceYCadaCuadrupleMasUno.cabe
#print axioms CodexBAvocetasTreceYCadaCuadrupleMasUno.da
#print axioms CodexBAvocetasTreceYCadaCuadrupleMasUno.lista
#print axioms CodexBAvocetasTreceYCadaCuadrupleMasUno.distinta
