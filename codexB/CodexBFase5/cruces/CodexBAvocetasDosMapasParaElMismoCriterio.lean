import CodexBAvocetasLosEstadosDeLasExcepciones

/- Codex B · R1203 · Avocetas. Equivalencias con las excepciones definitivas y con el mapa decidible a plazos variables. Cambiar de lector en cada piso no altera la exigencia. -/
namespace CodexBAvocetasDosMapasParaElMismoCriterio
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

def Exacto (d q : ℕ) := ∀i, 0< i → i<2^d → (Pasa A₀ d i ↔ Alta d i q)

def Final (d : ℕ) := ∀i, 0< i → i<2^d → (Pasa A₀ d i ↔ Juntas d i)

theorem desde_final (f : Final A₀ d) : Fiel A₀ d := by
  intro i p b
  exact ⟨fun h=>(f i p b).mpr (encuentro h),(f i p b).mp⟩

theorem desde_plazo (v : d+4≤q) (f : Exacto A₀ d q) : Fiel A₀ d := by
  intro i p b
  exact ⟨fun h=>(f i p b).mpr (amplia h v),fun h=>encuentro ((f i p b).mp h)⟩

theorem definitiva : Collatz ↔ ∃N, ∀H, ∃d≥H, ∃A : Lector N, Final A d := by
  constructor
  · intro h
    exact ⟨1,fun H=>⟨H,le_rfl,simple,fun i p _=>
      ⟨fun _=>todos h (by omega) (by omega),fun _=>rfl⟩⟩⟩
  rintro ⟨N,t⟩
  refine criterio.mpr ⟨N,fun H=>?_⟩
  obtain ⟨d,l,A,v⟩ := t H
  exact ⟨d,l,A,desde_final A v⟩

theorem finita : Collatz ↔ ∃N, ∀H, ∃d≥H, ∃q≥d+4, ∃A : Lector N, Exacto A d q := by
  constructor
  · intro h
    refine ⟨1,fun H=>?_⟩
    obtain ⟨d,l,b⟩ := CodexBAvocetasUnaParejaEnLugarDeDos.global.mp h H
    obtain ⟨q,f⟩ := (reloj d).mp b
    exact ⟨d,l,d+4+q,by omega,simple,fun i p w=>
      ⟨fun _=>amplia ((columna ..).mp (f i p w)) (by omega),fun _=>rfl⟩⟩
  rintro ⟨N,t⟩
  refine criterio.mpr ⟨N,fun H=>?_⟩
  obtain ⟨d,l,q,b,A,v⟩ := t H
  exact ⟨d,l,A,desde_plazo A b v⟩

def revisa (d q : ℕ) :=
  (List.range (2^d)).all (fun i=>decide (i=0) ||
    decide (A₀.acepta (lee A₀ A₀.inicio d i)=true ↔ toca q (i+2^d*2) (i+2^d*3)=true))

theorem revisado (d q : ℕ) : revisa A₀ d q=true ↔ Exacto A₀ d q := by
  simp only [revisa,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    lectura,Exacto,Pasa,Alta]
  constructor
  · intro f i p l
    exact (f i l).resolve_left (by omega)
  intro f i l
  rcases Nat.eq_zero_or_pos i with h|h
  · exact Or.inl h
  exact Or.inr (f i h l)

end CodexBAvocetasDosMapasParaElMismoCriterio
#print axioms CodexBAvocetasDosMapasParaElMismoCriterio.desde_final
#print axioms CodexBAvocetasDosMapasParaElMismoCriterio.desde_plazo
#print axioms CodexBAvocetasDosMapasParaElMismoCriterio.definitiva
#print axioms CodexBAvocetasDosMapasParaElMismoCriterio.finita
#print axioms CodexBAvocetasDosMapasParaElMismoCriterio.revisado
