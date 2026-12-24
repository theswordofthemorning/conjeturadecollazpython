import CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques

/- Codex B · R2006 · Avocetas. Un bloque de 485 pasos sirve para 222 repeticiones con la lista del núcleo y para 108550 con la lista de los programas. -/
namespace CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque (Malla despues antes enlaza)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total mueve gira suma_una)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total acotada varias agrupada)
open CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros (datos correcto potencias calcula valida)
open CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques (bloque corte descarta)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem cuatrocientos : Malla 485 := valida (by decide +kernel)

theorem certificado : bloque 485 24574 222 := by unfold bloque;decide +kernel

theorem censo : bloque 485 11999998 108550 := by unfold bloque;decide +kernel

end CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes
#print axioms CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes.cuatrocientos
#print axioms CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes.certificado
#print axioms CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes.censo
