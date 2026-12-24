import CodexBAvocetasLaBajadaEsUnAntecesor

/- Codex B · R1257 · Avocetas. Con las preguntas reducidas, toda columna se reúne o tiene las dos ramas resueltas por la altura anterior. -/
namespace CodexBAvocetasInduccionDesdeLasDosSalidas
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

theorem salida (v : Tramo Final (2^d) t) (h : Reducida d q)
    (f : Firma d i w y) (p : 0 < i) :
    Salida w y q ∨ (Final t (y+3^w*2) ∧ Final t (y+3^w*3)) := by
  have a : 0<w := by
    by_contra! r
    have l : w=0 := by omega
    subst w
    exact p.ne' (nulo f)
  obtain ⟨m,l,r⟩ := desde f
  by_cases u : Libera m w y
  · exact Or.inr (libera v l u)
  exact Or.inl (h _ l _ _ ((solo_firma ..).mpr ⟨a,(estreno ..).mpr r,u⟩))

theorem alternativa (v : Tramo Final (2^d) t) (h : Reducida d q) :
    Nivel (Alternativa (t+d) (q+d)) (2^d) := by
  intro i p l
  have f : Firma d i (peso d i) (iterar d i) := ⟨l,rfl,rfl⟩
  unfold Columna Alternativa
  rw [mul_comm 2 (2^d),mul_comm 3 (2^d)]
  rcases salida v h f p with c|⟨a,b⟩
  · exact Or.inl (traslada (m:=0) (by rw [iterar,baja f 2]) (by rw [iterar,baja f 3]) c)
  rw [←baja f 2] at a
  rw [←baja f 3] at b
  exact Or.inr ⟨despues a,despues b⟩

end CodexBAvocetasInduccionDesdeLasDosSalidas
#print axioms CodexBAvocetasInduccionDesdeLasDosSalidas.salida
#print axioms CodexBAvocetasInduccionDesdeLasDosSalidas.alternativa
