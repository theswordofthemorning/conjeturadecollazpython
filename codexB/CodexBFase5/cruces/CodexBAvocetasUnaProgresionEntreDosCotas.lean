import CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso

/- Codex B · R1557 · Avocetas. Para cada número de esquinas solicitado hay una progresión completa donde todas las listas quedan entre ese mínimo y un mismo cuadrado finito. -/
namespace CodexBAvocetasUnaProgresionEntreDosCotas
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

theorem acotada (m : ℕ) :
    ∃A>0,∃B>1,∃H,∀i,Termina (A*i+B) H ∧ Muchas (A*i+B) m := by
  obtain ⟨A,p,B,q,D,u⟩ := progresion m
  obtain ⟨C,c,E,_,K,v⟩ := uniforme p B
  refine ⟨A*C,by positivity,A*E+B,by omega,max D K,fun i=>?_⟩
  obtain ⟨a,l,h⟩ := u (C*i+E)
  obtain ⟨k,b,t⟩ := v i
  rw [show A*C*i+(A*E+B)=A*(C*i+E)+B by ring]
  exact ⟨sigue (basta a l t) (max_le_max le_rfl b),h⟩

end CodexBAvocetasUnaProgresionEntreDosCotas
#print axioms CodexBAvocetasUnaProgresionEntreDosCotas.acotada
