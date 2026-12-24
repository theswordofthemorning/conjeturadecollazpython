import CodexBAvocetasElMismoPlazoConMenosPreguntas

/- Codex B · R1259 · Avocetas. Equivalencia en el mismo piso con plazo libre y recuperación de un plazo para la lista anterior. -/
namespace CodexBAvocetasLaListaDeAntecesores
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
open CodexBAvocetasElMismoPlazoConMenosPreguntas (llegada camino)

theorem completa (h : Reducida d q) : Lista d (max q (total q d+1)) := by
  intro m l w y g
  by_cases u : Libera m w y
  · obtain ⟨a,b⟩ := libera (llegada h) (l.trans (Nat.le_succ _)) u
    exact amplia (cita a b) (by omega)
  exact amplia (h m l w y ⟨g,u⟩) (le_max_left ..)

theorem lista (d : ℕ) : (∃q, Lista d q) ↔ ∃q, Reducida d q :=
  ⟨fun ⟨q,h⟩=>⟨q,retira h⟩,fun ⟨_,h⟩=>⟨_,completa h⟩⟩

theorem tablero_menor (d : ℕ) : (∃q, tablero 0 1 0 d q=true) ↔ ∃q, Reducida d q :=
  (criterio d).trans (lista d)

theorem global : Collatz ↔ ∀H, ∃d≥H, ∃q, Reducida d q := by
  simp only [←lista]
  exact CodexBAvocetasLaListaExactaDeSalidas.global

end CodexBAvocetasLaListaDeAntecesores
#print axioms CodexBAvocetasLaListaDeAntecesores.completa
#print axioms CodexBAvocetasLaListaDeAntecesores.lista
#print axioms CodexBAvocetasLaListaDeAntecesores.tablero_menor
#print axioms CodexBAvocetasLaListaDeAntecesores.global
