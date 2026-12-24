import CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino

/- Codex B · R1989 · Avocetas. Un cálculo desde la última visita elimina todos los vecinos salvo el seis, sin cota de distancia ni de largo, cuando la diferencia de pesos nunca sobrepasa seis. -/
namespace CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota distintas)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango avanza)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone pesos)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (Techo antes limita baja)
open CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada (PasoFase retrocede)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz fin inicio previo regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa valida)
open CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope (marca revisa conserva obliga)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica por_lectura faltan)
open CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino (salto grande visita)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem hasta_seis : revisa (3^6) 131 raiz=true := by decide +kernel

theorem seis_cota : Unica 6 := por_lectura hasta_seis

end CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso
#print axioms CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso.hasta_seis
#print axioms CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso.seis_cota
