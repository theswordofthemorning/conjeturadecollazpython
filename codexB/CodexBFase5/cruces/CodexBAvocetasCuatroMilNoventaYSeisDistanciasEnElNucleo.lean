import CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias

/- Codex B · R1950 · Avocetas. El núcleo certifica las primeras 4096 distancias y distingue entre acabar la lectura un paso antes y certificarla en el último paso necesario. -/
namespace CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa visita avanza rango lee)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia grande descompone escala pesos bit)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (paso doble siguiente cuenta)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre impar_siguiente par_siguiente)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye cerrado ninguna)
open CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias (prueba descarte serie completo cubre)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem antes : prueba 201 148=false := by decide +kernel

theorem justo : prueba 202 148=true := by decide +kernel

theorem bloque : serie 218 0 4095=true := by decide +kernel

theorem lista : Descartadas 24574 := cubre bloque

end CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo
#print axioms CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.antes
#print axioms CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.justo
#print axioms CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.bloque
#print axioms CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lista
