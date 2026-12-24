import CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope

/- Codex B · R1974 · Avocetas. Se puede elegir una sola longitud de bloque para reproducir cualquier prefijo de K bits del catálogo, tanto en la guía directa como en las filas inversas. -/
namespace CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo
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

def Ventana (K z B : ℕ) := ∀m, (∃i,m≤ i ∧ i<m+B ∧ Activa (i+1) ∧ Franja (escala i) K z) ∧
    (∃s,0<s ∧ m≤s ∧ s<m+B ∧ Activa (s+1) ∧ Franja (1/fase (s+1)) K z)

theorem existe_ventana (h : Franja α K z) : ∃B>0,Ventana K z B := by
  obtain ⟨b,t,u⟩ := muchas h
  obtain ⟨c,_,v⟩ := recurrente h
  refine ⟨max b c,by omega,fun m=>?_⟩
  obtain ⟨i,p,q,r,w⟩ := u m
  obtain ⟨s,f,g,j,k,l⟩ := v m
  exact ⟨⟨i,p,by omega,r,w⟩,s,f,g,by omega,k,l⟩

theorem amplia (v : Ventana K z B) (h : B≤C) : Ventana K z C := by
  intro m
  obtain ⟨⟨i,p,q,r,w⟩,s,f,g,j,k,l⟩ := v m
  exact ⟨⟨i,p,by omega,r,w⟩,s,f,g,by omega,k,l⟩

theorem comun (K : ℕ) : ∃B>0,∀i≤K,Activa (i+1) → Ventana K (modelo K i) B := by
  suffices ∀N,∃B>0,∀i<N,i≤K → Activa (i+1) → Ventana K (modelo K i) B by
    obtain ⟨B,p,q⟩ := this (K+1)
    exact ⟨B,p,fun _ l=>q _ (by omega) l⟩
  intro N
  induction N with
  | zero => exact ⟨1,by decide,fun _ v=>by omega⟩
  | succ N ih =>
    obtain ⟨B,t,w⟩ := ih
    by_cases a : N≤K ∧ Activa (N+1)
    · obtain ⟨C,_,v⟩ := existe_ventana (lado (centro K).2 a.1 a.2)
      refine ⟨max B C,by omega,fun i l p h=>?_⟩
      rcases eq_or_ne i N with rfl|b
      · exact amplia v (le_max_right ..)
      exact amplia (w _ (by omega) p h) (le_max_left ..)
    refine ⟨B,t,fun i l p h=>w _ ?_ p h⟩
    have : i≠N := by rintro rfl;exact a ⟨p,h⟩
    omega

end CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo
#print axioms CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo.existe_ventana
#print axioms CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo.amplia
#print axioms CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo.comun
