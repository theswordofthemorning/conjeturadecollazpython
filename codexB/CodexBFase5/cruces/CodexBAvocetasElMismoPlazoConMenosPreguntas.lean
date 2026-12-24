import CodexBAvocetasInduccionDesdeLasDosSalidas

/- Codex B · R1258 · Avocetas. La reducción no cambia la cota de llegada a uno. -/
namespace CodexBAvocetasElMismoPlazoConMenosPreguntas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres)
open CodexBAvocetasSeDuplicaLaFranja (Tramo)
open CodexBAvocetasLaInduccionPorAlturas (Pares dobla)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (cita)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasTrasladarLaParejaAlta (Alta columna mueve ligera baja)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (tablero)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste orden techo pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo anteriores)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues duplica)
open CodexBAvocetasLasFirmasNuevasQueResisten (Dificil)
open CodexBAvocetasUnaSolaBajadaLiberaLaFirma (baja_ambas)
open CodexBAvocetasElPlazoDeLaListaDeFirmas (total formula)
open CodexBAvocetasLaListaExactaDeSalidas (criterio)
open CodexBAvocetasUnSaltoQueVuelveAlIntervalo (impares)
open CodexBAvocetasLaBajadaAlternaEnCadaPiso (pregunta)
open CodexBAvocetasLaColaComunDeLaColumna (escala)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Interior Libera Pendiente Reducida retira previa libera sube)
open CodexBAvocetasLaBajadaEsUnAntecesor (solo_firma incluye resto)
open CodexBAvocetasInduccionDesdeLasDosSalidas (alternativa)

theorem llegada (h : Reducida d q) : Tramo Final (2^(d+1)) (total q d) := by
  induction d with
  | zero => exact fun i p l=>inicial i p (by omega)
  | succ d ih =>
    rw [total]
    split
    next v =>
      have z : 2^(d+1+1)≤256 :=
        Nat.pow_le_pow_right (by decide) (by omega : d+1+1≤8)
      exact fun i p l=>inicial i p (l.trans_le z)
    next v =>
      have f := ih (previa h (by omega))
      have g := alternativa f h
      have j : Tramo Final (2^(d+1)) (total q d+(d+1)) :=
        fun i p l=>creciente (by omega) (f i p l)
      exact duplica g (by omega) (by omega) j

theorem camino (h : Reducida d q) (p : 0<n) (v : n<2^(d+1)) :
    ∃j, 2*j≤162+(d-7)*(32*q+17*(d+8)) ∧ iterar j n=1 := by
  obtain ⟨j,l,g⟩ := a_uno (llegada h n p v)
  have := formula d q
  exact ⟨j,by omega,g⟩

end CodexBAvocetasElMismoPlazoConMenosPreguntas
#print axioms CodexBAvocetasElMismoPlazoConMenosPreguntas.llegada
#print axioms CodexBAvocetasElMismoPlazoConMenosPreguntas.camino
