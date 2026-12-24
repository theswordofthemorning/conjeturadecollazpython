import CodexBAvocetasLasPendientesPorDebajoDeSeis

/- Codex B · R1210 · Avocetas. Los mapas de la pareja alta en cualquier plazo entre d+4 y una pendiente subcrítica requieren cada vez más estados, sea cierta o falsa Collatz. -/
namespace CodexBAvocetasNoBastanLosEstadosALosCuatroPasos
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
open CodexBAvocetasLoQueDebeCubrirUnLector (Cubre cubre uniforme)
open CodexBAvocetasSepararLaPendienteDelPolinomio (ancho inferior cota absorbe)
open CodexBAvocetasLasPendientesPorDebajoDeSeis (suficiente)

theorem pendiente (p : 0<a) (v : 2^b<6^a) (N : ℕ) :
    ∃H, ∀d≥H, ∀Q, ∀A : Lector N, Cubre A d Q → b*d<a*Q := by
  obtain ⟨H,u⟩ := uniforme N
  obtain ⟨J,s⟩ := CodexBAvocetasLasPendientesPorDebajoDeSeis.todas p v (4^N)
  exact ⟨H+J,fun d h Q A g=>s d (by omega) Q (u d (by omega) Q A g)⟩

theorem exacto (p : 0<a) (v : 2^b<6^a) (N : ℕ) :
    ∃H, ∀d≥H, ∀Q≥d+4, a*Q≤b*d → ∀A : Lector N, ¬Exacto A d Q := by
  obtain ⟨H,u⟩ := pendiente p v N
  exact ⟨H,fun d h Q l r A f=>r.not_gt (u d h Q A (cubre A l f))⟩

theorem cuatro (N t : ℕ) :
    ∃H, ∀d≥H, ∀Q, d+4≤Q → Q≤d+t → ∀A : Lector N, ¬Exacto A d Q := by
  obtain ⟨H,u⟩ := exacto (by decide : 0<1) (by decide : 2^2<6^1) N
  exact ⟨H+t,fun d h Q l r=>u d (by omega) Q l (by omega)⟩

theorem corte (N : ℕ) :
    ∃H, ∀d≥H, ∀A : Lector N, ¬Exacto A d (d+4) := by
  obtain ⟨H,u⟩ := cuatro N 4
  exact ⟨H,fun d h=>u d h _ le_rfl le_rfl⟩

end CodexBAvocetasNoBastanLosEstadosALosCuatroPasos
#print axioms CodexBAvocetasNoBastanLosEstadosALosCuatroPasos.pendiente
#print axioms CodexBAvocetasNoBastanLosEstadosALosCuatroPasos.exacto
#print axioms CodexBAvocetasNoBastanLosEstadosALosCuatroPasos.cuatro
#print axioms CodexBAvocetasNoBastanLosEstadosALosCuatroPasos.corte
