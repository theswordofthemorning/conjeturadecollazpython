import CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes

/- Codex B · R1961 · Avocetas. La condición de pesos parciales se conserva al trasladar una pareja al mismo resto binario. Desde la llegada común se conserva en todos los pasos siguientes. -/
namespace CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}

theorem inicial (p : Paralela L n (n+j)) (u : i≤L) (v : n≡x [MOD 2^i]) :
    ∀k≤ i,peso k x≤peso k (x+j) := by
  intro k t
  rw [←decide_pesos.mp v k t,←decide_pesos.mp (v.add_right j) k t]
  exact p.2.2 k (t.trans u)

theorem despues (p : Paralela L n (n+j)) (u : L≤M) :
    Paralela M n (n+j) := by
  have a := extiende (show Junta L n j from ⟨p.1,p.2.1⟩) u
  refine ⟨a.1,a.2,fun k _t=>?_⟩
  rcases le_total k L with l|l
  · exact p.2.2 _ l
  exact (extiende (show Junta L n j from ⟨p.1,p.2.1⟩) l).2.le

theorem traslada (p : Paralela L n (n+j)) (u : L≤M)
    (v : Franja α L n) (h : Franja α M x) : Paralela M x (x+j) := by
  have a := (misma v h u).mp (show Junta L n j from ⟨p.1,p.2.1⟩)
  have b : n≡x [MOD 2^L] := mismo_resto fun _ l=>unica v h l (l.trans u)
  exact despues ⟨a.1,a.2,inicial p le_rfl b⟩ u

theorem recorta (p : Paralela L n (n+j)) (u : L≤M) (v : Franja α L n)
    (h : Franja α M x) : Junta M x j :=
  extiende ((misma v h u).mp ⟨p.1,p.2.1⟩) u

end CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos
#print axioms CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.inicial
#print axioms CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.despues
#print axioms CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.traslada
#print axioms CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.recorta
