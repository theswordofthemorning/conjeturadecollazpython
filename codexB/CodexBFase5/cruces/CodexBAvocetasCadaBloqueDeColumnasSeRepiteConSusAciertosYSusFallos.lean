import CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas

/- Codex B · R1976 · Avocetas. Para cualquier distancia máxima J existe una espera que sirve a la vez para cualquier lista de reuniones ordenadas de esas columnas, sus tiempos exactos y sus ausencias. La espera no depende del largo, la fase ni el origen. -/
namespace CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos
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
open CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas (Inversa Directa inversa_de_copia directa_de_copia)

def Repite (J K B : ℕ) := ∀{α : ℚ} {L z : ℕ},Franja α L z → K≤L →
  ∀m,Inversa J L z K B m ∧ Directa J L z K B m

theorem ventanas (a : Limite J K) : ∃B>0,Repite J K B := by
  obtain ⟨B,p,c⟩ := comun K
  refine ⟨B+1,by omega,?_⟩
  intro α L z h t m
  obtain ⟨i,l,b,_,v⟩ := catalogo h t
  exact ⟨inversa_de_copia a h t v (c i l b) m,directa_de_copia a h t v (c i l b) m⟩

theorem todas (J : ℕ) (b : 3*J≤2^B) :
    ∃C>0,Repite J (18*J*(B+1)) C := ventanas (por_tamano b)

end CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos
#print axioms CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos.ventanas
#print axioms CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos.todas
