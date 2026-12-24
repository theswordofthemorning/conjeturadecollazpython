import CodexBAvocetasUnaVersionAcotadaDeLosExtremos

/- Codex B · R1572 · Avocetas. Dos funciones booleanas deciden la repetición de cualquier lista finita en alguna progresión o partiendo de un origen positivo concreto. -/
namespace CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion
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
open CodexBAvocetasUnaVersionAcotadaDeLosExtremos (lado cabe positivo Busca busca)

local instance (n d k : ℕ) : Decidable (Cita n d k) := by
  unfold Cita
  infer_instance

local instance (n d k : ℕ) : Decidable (Esquina n d k) := by
  unfold Esquina
  infer_instance

local instance (H n : ℕ) (I : Finset (ℕ × ℕ)) : Decidable (Cuadro H n I) := by
  unfold Cuadro
  infer_instance

local instance (n : ℕ) (I : Finset (ℕ × ℕ)) : Decidable (Busca n I) := by
  unfold Busca
  infer_instance

def prueba (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  decide (Busca n I ∧ Cuadro (lado I) n I)

def alguna (I : Finset (ℕ × ℕ)) :=
  decide (∃r<paso (lado I),prueba (paso (lado I)+r) I=true)

def desde (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  prueba n I && prueba (n+paso (lado I)) I

theorem correcta : prueba n I=true ↔ Ensayo (lado I) n I := by
  rw [prueba,decide_eq_true_eq,busca,Ensayo]

theorem cualquiera : alguna I=true ↔ Repite I := by
  rw [alguna,decide_eq_true_eq,decide_fila (cabe I) (positivo I),Ventana]
  simp only [correcta]

theorem origen (p : 0<n) : desde n I=true ↔ Fila n I := by
  rw [desde,Bool.and_eq_true,correcta,correcta,cualquier_origen (cabe I) (positivo I) p]

end CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion
#print axioms CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion.correcta
#print axioms CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion.cualquiera
#print axioms CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion.origen
