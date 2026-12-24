import CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis

/- Codex B · R1978 · Avocetas. En las primeras 4096 distancias, para todas las fases y todos los largos, sólo aparece la reunión ordenada a seis. El menor tope común es 33. -/
namespace CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos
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
open CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos (Repite ventanas todas)
open CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias (prueba)
open CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres (Banda perfil)
open CodexBAvocetasSoloUnaBandaParaLaReunionASeis (si_y_solo_si necesita)
open CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis (descarta lista comprueba)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem todos : lista 438 4096=true := by decide +kernel

theorem clasifica (h : Franja α L z) (t : 0<j) (b : j≤4096) :
    Paralela L z (z+j) ↔ j=6 ∧ 33≤L ∧ Banda α := by
  constructor
  · intro p
    obtain rfl := comprueba todos h t b p
    exact ⟨rfl,(si_y_solo_si h).mp p⟩
  rintro ⟨rfl,v⟩
  exact (si_y_solo_si h).mpr v

theorem treinta_y_tres : Limite 4096 33 := by
  intro α L z j h t b p
  obtain ⟨rfl,q,v⟩ := (clasifica h t b).mp p
  exact ⟨33,le_min q le_rfl,(si_y_solo_si (reduce_franja h q)).mpr ⟨le_rfl,v⟩⟩

theorem optimo (K : ℕ) : Limite 4096 K ↔ 33≤K := by
  constructor
  · intro a
    have h := perfil (show Banda (1024/729) by norm_num [Banda])
    obtain ⟨i,p,w⟩ := a h (by decide : 0<6) (by decide) CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.comun
    exact (necesita (reduce_franja h (by omega : i≤33)) w).trans (by omega)
  intro u α L z j h t b p
  obtain ⟨i,v,g⟩ := treinta_y_tres h t b p
  exact ⟨i,by omega,g⟩

end CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos
#print axioms CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos.todos
#print axioms CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos.clasifica
#print axioms CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos.treinta_y_tres
#print axioms CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos.optimo
