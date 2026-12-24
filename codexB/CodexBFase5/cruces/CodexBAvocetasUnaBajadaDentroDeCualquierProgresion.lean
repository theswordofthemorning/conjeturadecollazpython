import CodexBAvocetasLaParteImparYUnaDivisionElegida

/- Codex B · R1563 · Avocetas. Si el paso tiene exactamente r factores dos y la base es positiva, toda una subprogresión desciende al cabo de 2r más un paso. -/
namespace CodexBAvocetasUnaBajadaDentroDeCualquierProgresion
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida (Muchas progresion)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (largo menor)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasDosTestigosQueCierranElDiagrama (basta)
open CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso (uniforme)
open CodexBAvocetasUnaProgresionEntreDosCotas (acotada)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (completo)
open CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia (Iguales mismas repite)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open Reinicios (peso alzar)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (cara)
open CodexBPasoTernario (ajusta)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (cancela)
open CodexBAvocetasLaParteImparYUnaDivisionElegida (divide impar regula)

theorem baja (p : 0<n) (e : 2^(r+1)∣iterar r n) : iterar (r+(r+1)) n<n := by
  obtain ⟨z,h⟩ := e
  rw [sumar,h,(ceros ..).1]
  have l := maximo n r
  rw [h,mul_add,mul_one] at l
  have g : 3^r≤2^r*2^r := by
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) r
  have v : 3^r*(n+1)≤2^r*(2^(r+1)*n) := by
    calc
      _ ≤ (2^r*2^r)*(2*n) := Nat.mul_le_mul g (by omega)
      _ = _ := by rw [pow_succ];ring
  have a : 0<2^r := by positivity
  have u : 2^r*(2^(r+1)*z)<2^r*(2^(r+1)*n) := by omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left u)

theorem dentro (p : 0<A) (v : 0<B) :
    ∃C>0,∃b D,∀q,iterar D (A*(C*q+b)+B)<A*(C*q+b)+B := by
  obtain ⟨r,U,rfl,t⟩ := divide p
  obtain ⟨b,f⟩ := regula (impar t (peso r B)) (iterar r B) (r+1)
  refine ⟨2^(r+1),by positivity,b,r+(r+1),fun q=>baja (by positivity) ?_⟩
  rw [mul_assoc,add_comm _ B,(alzar ..).1,←mul_assoc (3^peso r B)]
  exact f q

end CodexBAvocetasUnaBajadaDentroDeCualquierProgresion
#print axioms CodexBAvocetasUnaBajadaDentroDeCualquierProgresion.baja
#print axioms CodexBAvocetasUnaBajadaDentroDeCualquierProgresion.dentro
