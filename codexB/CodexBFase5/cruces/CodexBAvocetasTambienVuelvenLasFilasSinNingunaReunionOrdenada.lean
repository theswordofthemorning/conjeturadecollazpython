import CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos

/- Codex B · R1979 · Avocetas. Entre dos apariciones de la columna seis vuelven filas activas fuera de la banda. Para ambos sentidos basta un intervalo explícito con plazos cinco y tres. -/
namespace CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada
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

theorem fases_fuera (m : ℕ) :
    (∃i,m≤ i ∧ i<m+8 ∧ Dentro (1/3) (5/12) i) ∧
    (∃i,m≤ i ∧ i<m+8 ∧ Dentro (4/5) 1 i) := by
  have a : Ancho (1/3) (5/12) 5 3 3 2 := by
    refine ⟨by constructor <;> decide,?_,?_,?_⟩ <;> norm_num [factor,inverso]
  have b : Ancho (4/5) 1 5 3 3 2 := by
    refine ⟨by constructor <;> decide,?_,?_,?_⟩ <;> norm_num [factor,inverso]
  exact ⟨cubre (by norm_num [Intervalo]) a m,cubre (by norm_num [Intervalo]) b m⟩

theorem no_inversa (m : ℕ) :
    ∃i,m≤ i ∧ i<m+9 ∧ Activa (i+1) ∧ ¬Banda (escala i) := by
  obtain ⟨i,b,c,_,q⟩ := (fases_fuera (m+1)).1
  have t : escala i=3*fase i := tres_fases (by omega : 0< i)
  refine ⟨i,by omega,by omega,cuando (by linarith),fun h=>?_⟩
  unfold Banda at h
  linarith only [q,t,h.1]

theorem no_directa (m : ℕ) :
    ∃i,m≤ i ∧ i<m+8 ∧ 2/3<fase i ∧ ¬Banda (1/fase i) := by
  obtain ⟨i,b,c,u,_⟩ := (fases_fuera m).2
  refine ⟨i,b,c,by linarith,fun h=>?_⟩
  have p : 0<fase i := positiva ..
  have t := h.1
  rw [le_div_iff₀ p] at t
  linarith

end CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada
#print axioms CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada.fases_fuera
#print axioms CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada.no_inversa
#print axioms CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada.no_directa
