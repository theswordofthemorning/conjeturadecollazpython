import CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura

/- Codex B · R1202 · Avocetas. Si Collatz falla, todo lector con número fijo de estados termina equivocándose en cada piso, aunque se le permita clasificar a voluntad los encuentros tardíos. -/
namespace CodexBAvocetasLosEstadosDeLasExcepciones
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

def Fiel (d : ℕ) := ∀i, 0< i → i<2^d →
    (Alta d i (d+4) → Pasa A₀ d i) ∧ (Pasa A₀ d i → Juntas d i)

def simple : Lector 1 := ⟨0,fun _ _=>0,fun _=>true⟩

theorem temprano (N : ℕ) :
    ∃H, ∀d≥H, ∀A : Lector N, Fiel A d → Bloque (Juntas d) d (4^N) := by
  obtain ⟨H,u⟩ := alineado (4^N)
  refine ⟨H,fun d h A l=>?_⟩
  obtain ⟨r,rfl,b,c,e⟩ := u d h
  apply obliga A _ (fun i p v=>(l i p v).2)
  refine ⟨b,c,fun j v=>?_⟩
  obtain ⟨p,w,g⟩ := e j v
  exact (l _ p w).1 g

theorem imposibilidad (h : ¬Collatz) (N : ℕ) :
    ∃H, ∀d≥H, ∀A : Lector N, ¬Fiel A d := by
  obtain ⟨H,t⟩ := temprano N
  obtain ⟨J,u⟩ := ninguno h (4^N)
  exact ⟨H+J,fun d b A g=>u d (by omega) (t d (by omega) A g)⟩

theorem trivial (h : Collatz) (d : ℕ) : Fiel simple d := by
  intro i p _
  exact ⟨fun _=>rfl,fun _=>todos h (by omega) (by omega)⟩

theorem criterio : Collatz ↔ ∃N, ∀H, ∃d≥H, ∃A : Lector N, Fiel A d := by
  constructor
  · exact fun h=>⟨1,fun H=>⟨H,le_rfl,simple,trivial h H⟩⟩
  rintro ⟨N,w⟩
  by_contra h
  obtain ⟨H,t⟩ := imposibilidad h N
  obtain ⟨d,v,A,u⟩ := w H
  exact t d v A u

end CodexBAvocetasLosEstadosDeLasExcepciones
#print axioms CodexBAvocetasLosEstadosDeLasExcepciones.temprano
#print axioms CodexBAvocetasLosEstadosDeLasExcepciones.imposibilidad
#print axioms CodexBAvocetasLosEstadosDeLasExcepciones.trivial
#print axioms CodexBAvocetasLosEstadosDeLasExcepciones.criterio
