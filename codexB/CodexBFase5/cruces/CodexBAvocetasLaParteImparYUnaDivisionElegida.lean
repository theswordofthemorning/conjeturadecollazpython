import CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota

/- Codex B · R1562 · Avocetas. Para una progresión de paso impar se puede imponer cualquier cantidad de divisiones en una subprogresión. -/
namespace CodexBAvocetasLaParteImparYUnaDivisionElegida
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

theorem divide (p : 0<A) : ∃r C,A=2^r*C ∧ C%2=1 := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases t : A%2=0
    · obtain ⟨r,C,b,u⟩ := ih (A/2) (by omega) (by omega)
      exact ⟨r+1,C,by rw [pow_succ',mul_assoc,←b];omega,u⟩
    exact ⟨0,A,by simp,by omega⟩

theorem impar (t : C%2=1) (r : ℕ) : (3^r*C)%2=1 := by
  induction r with
  | zero => simpa using t
  | succ r ih => rw [pow_succ',mul_assoc];omega

theorem pone (t : U%2=1) (w h : ℕ) : ∃b z,w+U*b=2^h*z := by
  induction h with
  | zero => exact ⟨0,w,by simp⟩
  | succ h ih =>
    obtain ⟨b,z,a⟩ := ih
    by_cases q : z%2=0
    · exact ⟨b,z/2,by rw [a,pow_succ,mul_assoc,show 2*(z/2)=z by omega]⟩
    refine ⟨b+2^h,(z+U)/2,?_⟩
    rw [mul_add,←add_assoc,a,pow_succ,mul_assoc,show 2*((z+U)/2)=z+U by omega]
    ring

theorem regula (t : U%2=1) (w h : ℕ) :
    ∃b,∀q,2^h∣w+U*(2^h*q+b) := by
  obtain ⟨b,z,a⟩ := pone t w h
  refine ⟨b,fun q=>⟨U*q+z,?_⟩⟩
  rw [mul_add (2^h) (U*q),←a]
  ring

end CodexBAvocetasLaParteImparYUnaDivisionElegida
#print axioms CodexBAvocetasLaParteImparYUnaDivisionElegida.divide
#print axioms CodexBAvocetasLaParteImparYUnaDivisionElegida.impar
#print axioms CodexBAvocetasLaParteImparYUnaDivisionElegida.pone
#print axioms CodexBAvocetasLaParteImparYUnaDivisionElegida.regula
