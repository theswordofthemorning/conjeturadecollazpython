import CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada

/- Codex B · R1980 · Avocetas. Para 4096 columnas hay dos listas posibles a partir del largo 33. Corresponden a estar dentro o fuera de la banda de la columna seis. Ambas aparecen en 27 índices en cualquier sentido. -/
namespace CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete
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
open CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos (todos clasifica treinta_y_tres optimo)
open CodexBAvocetasDosRotacionesEnLaBandaDeSeis (retorno)
open CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas (techo)
open CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar (condicion)
open CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo (turno plazo)
open CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis (equivalencia)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (cubre)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso positiva)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (tres_fases)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (fase_mayor)
open CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada (fases_fuera no_inversa no_directa)

theorem dos_perfiles (w : Franja α L z) (v : Franja β M x) (p : 33≤L) (q : 33≤M) :
    Perfil 4096 L z M x ↔ (Banda α ↔ Banda β) := by
  constructor
  · intro h
    have r := h 6 (by decide) (by decide) 33
    rw [min_eq_left p,min_eq_left q,si_y_solo_si (reduce_franja w p),
      si_y_solo_si (reduce_franja v q)] at r
    simpa only [le_refl,true_and] using r
  intro h j a b i
  rw [clasifica (reduce_franja w (min_le_right _ _)) a b,
    clasifica (reduce_franja v (min_le_right _ _)) a b,h,
    le_min_iff,le_min_iff,and_iff_left p,and_iff_left q]

theorem misma_inversa (α : ℚ) (m : ℕ) :
    ∃i,m≤ i ∧ i<m+27 ∧ Activa (i+1) ∧ (Banda α ↔ Banda (escala i)) := by
  by_cases t : Banda α
  · obtain ⟨i,b,c,p⟩ := (techo 27).mpr le_rfl m
    exact ⟨i,b,c,condicion p,iff_of_true t p⟩
  obtain ⟨i,b,c,u,p⟩ := no_inversa m
  exact ⟨i,b,by omega,u,iff_of_false t p⟩

theorem misma_directa (α : ℚ) (m : ℕ) :
    ∃i,m≤ i ∧ i<m+27 ∧ 2/3<fase i ∧ (Banda α ↔ Banda (1/fase i)) := by
  by_cases t : Banda α
  · obtain ⟨i,b,c,p⟩ := (plazo 27).mpr le_rfl m
    have u : 2/3<fase i := lt_trans (by norm_num [CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.bajo] :
      (2:ℚ)/3<CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.bajo) p.1
    exact ⟨i,b,c,u,iff_of_true t ((equivalencia _).mpr p)⟩
  obtain ⟨i,b,c,u,p⟩ := no_directa m
  exact ⟨i,b,by omega,u,iff_of_false t p⟩

end CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete
#print axioms CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete.dos_perfiles
#print axioms CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete.misma_inversa
#print axioms CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete.misma_directa
