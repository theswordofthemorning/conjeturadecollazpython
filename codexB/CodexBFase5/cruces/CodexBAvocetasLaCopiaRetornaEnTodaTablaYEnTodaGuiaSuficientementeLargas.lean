import CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo

/- Codex B · R1975 · Avocetas. Se transfiere un mismo resto a dos ventanas, una para las filas de cualquier tabla y otra para las visitas de cualquier guía directa. Las posiciones se eligen antes que los orígenes. -/
namespace CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas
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
open CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope (modelo catalogo tabla encuentro)
open CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo (Ventana existe_ventana amplia comun)

open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (franja)

def Inversa (J L z K B m : ℕ) := ∃i,m≤ i ∧ i<m+B ∧ Activa (i+1) ∧
    ∀M u,m+B≤M → K≤M → Centro M u → Perfil J L z M (fila M i u)

def Directa (J L z K B m : ℕ) := ∃i,m≤ i ∧ i<m+B ∧ Activa i ∧
    ∀M u,Ras (i+M) u → K≤M → Perfil J L z M (iterar i u)

theorem inversa_de_copia (a : Limite J K) (w : Franja α L z) (b : K≤L)
    (r : z≡x [MOD 2^K]) (h : Ventana K x B) (m : ℕ) :
    Inversa J L z K (B+1) m := by
  obtain ⟨i,p,q,t,e⟩ := (h m).1
  refine ⟨i,p,by omega,t,fun M u c _l d=>?_⟩
  have f := lado d (by omega : i≤M) t
  have g : x≡fila M i u [MOD 2^K] := mismo_resto fun _ l=>unica e f l (by omega)
  exact copia a w f b (by omega) (r.trans g)

theorem directa_de_copia (a : Limite J K) (w : Franja α L z) (b : K≤L)
    (r : z≡x [MOD 2^K]) (h : Ventana K x B) (m : ℕ) :
    Directa J L z K (B+1) m := by
  obtain ⟨s,p,q,t,e,v⟩ := (h m).2
  refine ⟨s+1,by omega,by omega,e,fun M u d c=>?_⟩
  have f := franja p d e
  have g : x≡iterar (s+1) u [MOD 2^K] := mismo_resto fun _ l=>unica v f l (by omega)
  exact copia a w f b (by omega) (r.trans g)

end CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas
#print axioms CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas.inversa_de_copia
#print axioms CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas.directa_de_copia
