import CodexBAvocetasCadaSeisDistanciasBastaLeerDos

/- Codex B · R2081 · Avocetas. El primer tramo de 2048 distancias fija el convenio de extremos. El cálculo se hace por reducción en el núcleo. -/
namespace CodexBAvocetasLosDosRestosSeMiranPorTramosCortos
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia factoriza)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango lee avanza visita)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone bit)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (paso cuenta siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre impar_siguiente par_siguiente)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado ninguna excluye)
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (antes)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (Test crece)
open CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes (uno_exacto dos_exacto)
open CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce (queda)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (identidad_distancia)
open CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres (ternario)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita (por_fecha suma_cola)
open CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada (limite empate)
open CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso (par_anterior sin_tres obliga)
open CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta (fecha destino)
open CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior (nueve once)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal (Filtro Formas inicial)
open CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro (previa)
open CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar (par actual)
open CodexBAvocetasCadaSeisDistanciasBastaLeerDos (mira dos tramo Paquete recoge une convierte)

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem primero : Paquete 1152 0 1023 := by
  apply recoge (k:=1023)
  decide +kernel

end CodexBAvocetasLosDosRestosSeMiranPorTramosCortos
#print axioms CodexBAvocetasLosDosRestosSeMiranPorTramosCortos.primero
