import CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos

/- Codex B · R1973 · Avocetas. En cualquier largo a partir del tope, todos los perfiles de reuniones de un bloque de distancias están representados por las filas activas de una única tabla. Cada fila se prolonga en todas las tablas mayores. -/
namespace CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos (despues traslada)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (muchas)
open CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos (corto)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente)
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (ancla)
open CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble (origen centro)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas (Limite reduce_franja por_tamano finito)
open CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos (Perfil minimos misma_firma a_igual_resto copia)

def modelo (K i : ℕ) := fila K i (origen K)

theorem catalogo (w : Franja α L z) (p : K≤L) :
    ∃i≤K,Activa (i+1) ∧ Franja (escala i) K (modelo K i) ∧ z≡modelo K i [MOD 2^K] := by
  obtain ⟨i,t,b,u⟩ := ancla (reduce_franja w p)
  have v := lado (centro K).2 t b
  exact ⟨i,t,b,v,mismo_resto fun _ h=>unica u v h h⟩

theorem tabla (a : Limite J K) (w : Franja α L z) (p : K≤L) :
    ∃i≤K,Activa (i+1) ∧ Perfil J L z K (modelo K i) := by
  obtain ⟨i,t,b,h,l⟩ := catalogo w p
  exact ⟨i,t,b,copia a w h p le_rfl l⟩

theorem encuentro (a : Limite J K) (h : Centro M u) (q : K≤M)
    (t : i≤K) (b : Activa (i+1)) : Perfil J K (modelo K i) M (fila M i u) := by
  have w := lado (centro K).2 t b
  have v := lado h (t.trans q) b
  exact copia a w v le_rfl q (mismo_resto fun _ l=>unica w v l (l.trans q))

end CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope
#print axioms CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope.catalogo
#print axioms CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope.tabla
#print axioms CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope.encuentro
