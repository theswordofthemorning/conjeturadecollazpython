import CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas

/- Codex B · R1559 · Avocetas. En la progresión con un cuadrado común se extrae otra con exactamente las mismas esquinas en todas las fechas. -/
namespace CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia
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

def Iguales (x y : ℕ) := ∀d k,Esquina x d k ↔ Esquina y d k

theorem mismas (a : Iguales x y) (D K : ℕ) :
    Dentro x D K ↔ Dentro y D K := by
  rw [por_esquinas,por_esquinas]
  simp only [a _ _]

theorem repite (m : ℕ) :
    ∃A>0,∃B>1,Muchas B m ∧ ∀q,Iguales (A*q+B) B := by
  obtain ⟨A,p,B,b,H,t⟩ := acotada m
  have x : 0<paso H := by rw [seis];positivity
  have w := Nat.le_mul_of_pos_left (paso H) p
  have u := t (paso H)
  refine ⟨A*paso H,by positivity,A*paso H+B,by omega,u.2,fun q=>?_⟩
  have e : A*paso H*q+(A*paso H+B)=A*paso H+B+paso H*(A*q) := by ring
  rw [e]
  apply completo (by omega : paso H≤A*paso H+B) u.1
  rw [show A*paso H+B+paso H*(A*q)=A*(paso H+paso H*q)+B by ring]
  exact (t _).1

end CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia
#print axioms CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia.mismas
#print axioms CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia.repite
