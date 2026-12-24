import CodexBAvocetasUnCuadroComunEnCualquierFamilia

/- Codex B · R1574 · Avocetas. En toda progresión hay una subprogresión de orígenes mayores que uno con una única lista de plazos mínimos. -/
namespace CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasReconocerUnaListaEntreDosExtremos (Cabe Cuadro Ensayo cierra completa lee)
open CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista (grande misma repite_aqui)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite Ventana decide_fila)
open CodexBAvocetasLaPruebaFinitaDeCualquierOrigen (cualquier_origen)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasDosTestigosQueCierranElDiagrama (basta)
open CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso (uniforme)
open CodexBAvocetasUnaBajadaDentroDeCualquierProgresion (dentro)
open CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir (cero)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (completo)
open CodexBAvocetasUnCuadroComunEnCualquierFamilia (acotada)

theorem subfila (p : 0<A) (v : 0<B) :
    ∃C>0,∃b>0,∃I,∀q,Lista (A*(C*q+b)+B) I := by
  obtain ⟨M,m,r,H,h⟩ := acotada p v
  have f : 0<paso H := by rw [seis];positivity
  let n := A*(M*paso H+r)+B
  have l : paso H≤n :=
    (Nat.le_mul_of_pos_left _ m).trans ((Nat.le_add_right ..).trans
      ((Nat.le_mul_of_pos_left _ p).trans (Nat.le_add_right ..)))
  obtain ⟨I,t⟩ := hay_lista n
  refine ⟨M*paso H,by positivity,M*paso H+r,by positivity,I,fun q=>?_⟩
  have e : A*(M*paso H*q+(M*paso H+r))+B=n+paso H*(A*M*q) := by unfold n;ring
  have z : Termina (n+paso H*(A*M*q)) H := by
    rw [show n+paso H*(A*M*q)=A*(M*(paso H+paso H*q)+r)+B by unfold n;ring]
    exact h _
  rw [e]
  exact fun d k=>(t d k).trans (completo l (h (paso H)) _ z d k).symm

theorem arbitraria (p : 0<A) (B : ℕ) :
    ∃C>0,∃b,A*b+B>1 ∧ ∃I,∀q,Lista (A*(C*q+b)+B) I := by
  obtain ⟨C,c,b,v,I,h⟩ := subfila p (by positivity : 0<A+B)
  have t : 0<A*b := by positivity
  refine ⟨C,c,b+1,by rw [mul_add,mul_one];omega,I,fun q=>?_⟩
  rw [show A*(C*q+(b+1))+B=A*(C*q+b)+(A+B) by ring]
  exact h q

end CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion
#print axioms CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion.subfila
#print axioms CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion.arbitraria
