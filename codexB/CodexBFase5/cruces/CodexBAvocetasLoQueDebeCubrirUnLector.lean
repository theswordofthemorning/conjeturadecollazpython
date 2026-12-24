import CodexBAvocetasElCosteDeUnBloqueCompleto

/- Codex B · R1207 · Avocetas. Basta exigir el sí para la pareja alta temprana y permitir para cada sí cualquier pareja hasta Q. Un lector pequeño aún obliga a un bloque costoso. -/
namespace CodexBAvocetasLoQueDebeCubrirUnLector
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasTrasladarLaParejaAlta (Alta baja)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasParejas (Empareja falla)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma)
open CodexBAvocetasDecision (encuentro)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj)
open IgualdadIdentitaria (Identicos Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnBloqueAlineadoEnCadaAltura (Lleno dentro alineado)
open CodexBAvocetasEnCadaPrefijoHayExcepciones (Juntas acotado)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBAvocetasTrasladarLaParejaAlta (columna)
open CodexBAvocetasUnSoloPrefijoDeLongitudAcotada (Bloque ninguno)
open CodexBAvocetasLaLecturaDeLasColumnas (Lector lee Pasa ultimo junta primero)
variable (A₀ : Lector N)
open CodexBAvocetasDosConjuntosDeEstados (entrada salida llega segura completo)
open CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida (periodo)
open CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura (obliga)
open CodexBAvocetasLosEstadosDeLasExcepciones (Fiel simple imposibilidad criterio)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasDosMapasParaElMismoCriterio (Exacto)
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasLasDosEscalasDelReflejo (escala)
open CodexBAvocetasLosLimitesDeCadaRazon (Rango)
open CodexBAvocetasContarLosBloques (claves)
open CodexBAvocetasLasSeisParejasAisladas (Separadas comunes)
open CodexBAvocetasLaMitadDeCadaPrefijo (zona largo orden posicion extremo)
open CodexBAvocetasUnaSeparacionDentroDelBloque (bastantes admite necesario)
open CodexBAvocetasElCosteDeUnBloqueCompleto (coste margen grande)
open CodexBAvocetasElPolinomioFrenteAlExponencial (sexto)

def Cubre (d Q : ℕ) := ∀i, 0< i → i<2^d →
    (Alta d i (d+4) → Pasa A₀ d i) ∧ (Pasa A₀ d i → admite d Q i)

theorem acepta (h : Alta d i Q) : admite d Q i := by
  intro g
  apply g 2 3 (by decide) (by decide)
  rw [forma,forma,mul_comm 2 (2^d),mul_comm 3 (2^d)]
  exact h

theorem cubre (v : d+4≤Q) (f : Exacto A₀ d Q) : Cubre A₀ d Q := by
  exact fun i p l=>⟨fun h=>(f i p l).mpr (amplia h v),fun h=>acepta ((f i p l).mp h)⟩

theorem uniforme (N : ℕ) : ∃H, ∀d≥H, ∀Q, ∀A : Lector N,
    Cubre A d Q → Bloque (admite d Q) d (4^N) := by
  obtain ⟨H,y⟩ := alineado (4^N)
  refine ⟨H,fun d h Q A l=>?_⟩
  obtain ⟨r,rfl,b,c,e⟩ := y d h
  apply obliga A _ (fun i p v=>(l i p v).2)
  refine ⟨b,c,fun j v=>?_⟩
  obtain ⟨p,w,g⟩ := e j v
  exact (l _ p w).1 g

theorem desigualdad (N : ℕ) : ∃H, ∀d≥H, ∀Q, ∀A : Lector N,
    Cubre A d Q → 6^d<6^(4^N+margen (4^N) Q)*2^Q := by
  obtain ⟨H,l⟩ := uniforme N
  exact ⟨H,fun d v Q A h=>coste (l d v Q A h)⟩

end CodexBAvocetasLoQueDebeCubrirUnLector
#print axioms CodexBAvocetasLoQueDebeCubrirUnLector.acepta
#print axioms CodexBAvocetasLoQueDebeCubrirUnLector.cubre
#print axioms CodexBAvocetasLoQueDebeCubrirUnLector.uniforme
#print axioms CodexBAvocetasLoQueDebeCubrirUnLector.desigualdad
