import CodexBAvocetasLaBajadaAlternaEnCadaPiso

/- Codex B · R1254 · Avocetas. Una pregunta se puede retirar si cada salida alta es alcanzable desde un positivo menor que el tamaño del tablero en a lo sumo m pasos. Los antecesores pueden ser diferentes. -/
namespace CodexBAvocetasDosAntecesoresDelPisoInferior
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

def Interior (m x : ℕ) := ∃n, 0<n ∧ n<2^m ∧ ∃k≤m, iterar k n=x

def Libera (m w y : ℕ) := Interior m (y+3^w*2) ∧ Interior m (y+3^w*3)

def Pendiente (m w y : ℕ) := Dificil m w y ∧ ¬Libera m w y

def Reducida (d q : ℕ) := ∀m≤d, ∀w y, Pendiente m w y → Salida w y q

theorem retira (h : Lista d q) : Reducida d q :=
  fun m l w y t=>h m l w y t.1

theorem previa (h : Reducida d q) (u : n≤d) : Reducida n q :=
  fun m l=>h m (l.trans u)

theorem interior (v : Tramo Final (2^d) t) (u : m≤d) (e : Interior m x) :
    Final t x := by
  obtain ⟨n,p,b,k,_,rfl⟩ := e
  exact delante (v n p (b.trans_le (Nat.pow_le_pow_right (by decide) u))) k

theorem libera (v : Tramo Final (2^d) t) (u : m≤d) (e : Libera m w y) :
    Final t (y+3^w*2) ∧ Final t (y+3^w*3) :=
  ⟨interior v u e.1,interior v u e.2⟩

theorem sube (h : 0<B) (z : x+1=3^k*B) (l : k≤m) (b : 2^k*B≤2^m)
    (p : 1<2^k*B) : Interior m x := by
  exact ⟨2^k*B-1,by omega,by omega,k,l,by rw [impares h,←z];omega⟩

end CodexBAvocetasDosAntecesoresDelPisoInferior
#print axioms CodexBAvocetasDosAntecesoresDelPisoInferior.retira
#print axioms CodexBAvocetasDosAntecesoresDelPisoInferior.previa
#print axioms CodexBAvocetasDosAntecesoresDelPisoInferior.interior
#print axioms CodexBAvocetasDosAntecesoresDelPisoInferior.libera
#print axioms CodexBAvocetasDosAntecesoresDelPisoInferior.sube
