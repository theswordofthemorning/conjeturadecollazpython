import CodexBAvocetasUnaBajadaDentroDeCualquierProgresion

/- Codex B · R1564 · Avocetas. Si la base no es múltiplo de tres, una potencia fija de dos lleva toda una subprogresión hasta menos uno módulo una potencia de tres suficiente. -/
namespace CodexBAvocetasAjustarElOrigenLibreDeTres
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
open CodexBAvocetasUnaBajadaDentroDeCualquierProgresion (dentro)

theorem fija (t : B%3≠0) (k : ℕ) : ∃s w,2^s*B+1=3^k*w := by
  have a : 0<3^k := by positivity
  have q : (3^(k+1)-1)%3≠0 := by rw [pow_succ'];omega
  obtain ⟨s,v,_,g⟩ := ajusta q t 0 (k+1)
  have p : 0<3^(k+1) := by positivity
  exact ⟨s,3*(v+1),by rw [g,←mul_assoc,←pow_succ,mul_add,mul_one];omega⟩

theorem ajustada_cero (p : 0<A) (t : B%3≠0) :
    ∃s b,0<b ∧ ∀j,∃z,
      2^s*(A*(3^(2*(s+2))*j+b)+B)+1=3^(2*(s+2))*z := by
  obtain ⟨k,C,rfl,u⟩ := separa p
  obtain ⟨s,w,g⟩ := fija t k
  obtain ⟨b,q,f⟩ := cancela (unidad u s) (2*(s+2)) w
  refine ⟨s,b,q,fun j=>?_⟩
  obtain ⟨z,e⟩ := f j
  refine ⟨3^k*z,?_⟩
  calc
    _ = 3^k*(2^s*C)*(3^(2*(s+2))*j+b)+(2^s*B+1) := by ring
    _ = 3^k*(2^s*C*(3^(2*(s+2))*j+b)+w) := by rw [g];ring
    _ = _ := by rw [e];ring

end CodexBAvocetasAjustarElOrigenLibreDeTres
#print axioms CodexBAvocetasAjustarElOrigenLibreDeTres.fija
#print axioms CodexBAvocetasAjustarElOrigenLibreDeTres.ajustada_cero
