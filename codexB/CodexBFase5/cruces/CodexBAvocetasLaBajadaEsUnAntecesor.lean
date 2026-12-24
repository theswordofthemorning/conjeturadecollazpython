import CodexBAvocetasLasExcepcionesQueSeRetiranSiempre

/- Codex B · R1256 · Avocetas. La condición de que todas las copias resistan es redundante al exigir que falte un antecesor en al menos una salida. -/
namespace CodexBAvocetasLaBajadaEsUnAntecesor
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

theorem resto (l : k≤d) (a : 0<x) (r : iterar k x<2^d) : Interior d (iterar d x) := by
  refine ⟨iterar k x,positivo a _,r,d-k,by omega,?_⟩
  rw [←sumar,Nat.add_sub_of_le l]

theorem incluye (f : Firma d i w y) (u : ¬Resiste d i) : Libera d w y := by
  unfold Resiste at u
  push Not at u
  obtain ⟨k,l,r⟩ := u
  unfold Libera
  rw [←baja f 2,←baja f 3]
  exact ⟨resto l (by positivity) ((orden l).trans r),resto l (by positivity) r⟩

theorem solo_firma (d w y : ℕ) :
    Pendiente d w y ↔ 0<w ∧ Nueva d w y ∧ ¬Libera d w y := by
  constructor
  · exact fun u=>⟨u.1.1,u.1.2.1,u.2⟩
  rintro ⟨a,b,c⟩
  exact ⟨⟨a,b,fun _ f=>Classical.byContradiction fun h=>c (incluye f h)⟩,c⟩

end CodexBAvocetasLaBajadaEsUnAntecesor
#print axioms CodexBAvocetasLaBajadaEsUnAntecesor.resto
#print axioms CodexBAvocetasLaBajadaEsUnAntecesor.incluye
#print axioms CodexBAvocetasLaBajadaEsUnAntecesor.solo_firma
