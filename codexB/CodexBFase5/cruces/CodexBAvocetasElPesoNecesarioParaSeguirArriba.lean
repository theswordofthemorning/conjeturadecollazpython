import CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion

/- Codex B · R1575 · Avocetas. Un origen al menos tan grande como tres elevado al plazo que no ha bajado en esa fecha necesita tres quintos de pasos impares. -/
namespace CodexBAvocetasElPesoNecesarioParaSeguirArriba
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (riesgos)
open CodexBAvocetasDosSumandosParaLaImagen (pesadas)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (muchas)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte cota)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (escala minimo alto alcanza)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (cubre eje)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (cara)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}

theorem pequena (a : 5*w<3*H) : 3^w<2^H := by
  by_contra! t
  have u := Nat.pow_le_pow_left t 5
  rw [←pow_mul,←pow_mul,mul_comm H 5,mul_comm w 5] at u
  have v := Nat.pow_lt_pow_right (by decide : 1<3) a
  have h := Nat.pow_le_pow_left (by decide : 3^3≤2^5) H
  rw [←pow_mul,←pow_mul] at h
  exact v.not_ge (h.trans u)

theorem desciende (p : 3^H≤n) (a : 5*peso H n<3*H) : iterar H n<n := by
  have g := diferencia H n
  have s : 0<2^H := by positivity
  have u := Nat.mul_le_mul_right n (show 3^peso H n+1≤2^H from pequena a)
  rw [Nat.succ_mul] at u
  refine Nat.lt_of_mul_lt_mul_left (show 2^H*iterar H n<2^H*n from ?_)
  rw [identidad]
  omega

def pesados (H N : ℕ) := (range N).filter fun n=>3*H≤5*peso H n

theorem fuera (p : 3^H≤n) (l : n<N) (t : n∉pesados H N) : iterar H n<n :=
  desciende p (lt_of_not_ge fun q=>t (mem_filter.mpr ⟨mem_range.mpr l,q⟩))

end CodexBAvocetasElPesoNecesarioParaSeguirArriba
#print axioms CodexBAvocetasElPesoNecesarioParaSeguirArriba.pequena
#print axioms CodexBAvocetasElPesoNecesarioParaSeguirArriba.desciende
#print axioms CodexBAvocetasElPesoNecesarioParaSeguirArriba.fuera
