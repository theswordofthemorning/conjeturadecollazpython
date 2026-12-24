import CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete

/- Codex B · R1981 · Avocetas. Para todas las listas de los primeros 4096 vecinos la longitud común de lectura es 33 y la espera común de repetición es 27. Ambos valores son óptimos. -/
namespace CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos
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
open CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete (dos_perfiles misma_inversa misma_directa)

theorem alcanza (h : 27≤B) : Repite 4096 33 B := by
  intro α L z w l m
  obtain ⟨i,p,q,a,t⟩ := misma_inversa α m
  obtain ⟨k,u,v,b,g⟩ := misma_directa α m
  refine ⟨⟨i,p,by omega,a,fun M y d c r=>?_⟩,k,u,by omega,(fase_mayor k).mpr b.le,fun M y r c=>?_⟩
  · exact (dos_perfiles w (lado r (by omega) a) l c).mpr t
  exact (dos_perfiles w (CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.franja r b) l c).mpr g

theorem necesaria (h : Repite 4096 33 B) : 27≤B := by
  have t : Banda (1024/729) := by norm_num [Banda]
  have w := perfil t
  refine (techo B).mp (fun m=>?_)
  obtain ⟨i,p,q,a,f⟩ := (h w le_rfl m).1
  have r := centro (m+B+33)
  have u := f _ _ (by omega : m+B≤m+B+33) (by omega) r.2
  have v := lado r.2 (by omega : i≤m+B+33) a
  exact ⟨i,p,q,((dos_perfiles w v le_rfl (by omega)).mp u).mp t⟩

theorem justo (B : ℕ) : Repite 4096 33 B ↔ 27≤B := ⟨necesaria,alcanza⟩

end CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos
#print axioms CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos.alcanza
#print axioms CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos.necesaria
#print axioms CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos.justo
