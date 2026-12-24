import CodexBAvocetasDosAntecesoresDelPisoInferior

/- Codex B · R1255 · Avocetas. En toda altura impar desde cinco se ahorra una pregunta que resistía en todas sus copias. Los dos antecesores son dieciséis y veintidós veces cuatro a la n, menos uno. -/
namespace CodexBAvocetasLasExcepcionesQueSeRetiranSiempre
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

theorem antecesor (p : 0<x) (r : x≤16) (n : ℕ) (e : y+1=3^(2*n+1)*x) :
    Interior (5+2*n) y := by
  have h : 0<4^n := by positivity
  apply sube p e (by omega)
  · rw [pow_succ,escala,pow_add,escala]
    calc
      _ ≤ 4^n*2*16 := Nat.mul_le_mul_left _ r
      _ = _ := by ring
  rw [pow_succ,escala]
  have := Nat.le_mul_of_pos_right (4^n*2) p
  omega

theorem siempre (n : ℕ) : Libera (5+2*n) (2*n+2) (3^(2*n)*6-1) := by
  have b : 0<3^(2*n) := by positivity
  constructor
  · apply antecesor (by decide : 0<8) (by decide)
    rw [pow_add 3 (2*n) 2,pow_succ 3 (2*n)]
    omega
  apply antecesor (by decide : 0<11) (by decide)
  rw [pow_add 3 (2*n) 2,pow_succ 3 (2*n)]
  omega

theorem estricta (n : ℕ) : Dificil (5+2*n) (2*n+2) (3^(2*n)*6-1) ∧
    ¬Pendiente (5+2*n) (2*n+2) (3^(2*n)*6-1) :=
  ⟨pregunta n,fun g=>g.2 (siempre n)⟩

end CodexBAvocetasLasExcepcionesQueSeRetiranSiempre
#print axioms CodexBAvocetasLasExcepcionesQueSeRetiranSiempre.antecesor
#print axioms CodexBAvocetasLasExcepcionesQueSeRetiranSiempre.siempre
#print axioms CodexBAvocetasLasExcepcionesQueSeRetiranSiempre.estricta
