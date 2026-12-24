import CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha

/- Codex B · R2018 · Avocetas. Se certifican los últimos plazos que pasan la comparación con las dos sumas de fases. Cada lista usa la posición cero para el tramo más reciente. -/
namespace CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras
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
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (llega unica)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total)
open CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio (Proteccion lleva)
open CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues (valor peso_minimo tope tope_estricto)
open CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja (posible maxima caso valor_suma suma_maxima)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (crece cuenta Test falla)
open CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas (fase_positiva directa reescala recorta)
open CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos (unidad lee mul_i mul_s pos nneg uno adicion multiplo suelo techo menor mayor)
open CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases (Ficha Bien Cabe factor_final une fase_unida interior)
open CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos (creciente inicio primera correcta)
open CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga (elige leer bien_elegida correcto)
open CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha (borde_de_suma confirma frontera)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def corta : List (ℕ × ℕ) := [
  (0,0),(1,0),(0,1),(1,0),(2,0),(0,1),(0,2),(1,0),(2,0),(3,0),
  (0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(1,0),(2,0),
  (3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),
  (13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),
  (23,0),(0,1),(36,42),(33,0),(28,0),(28,0),(29,0),(30,0),(31,0),(32,0),
  (33,0),(9,0),(10,0)]

def larga : List (ℕ × ℕ) := [
  (0,0),(1,0),(0,1),(1,0),(2,0),(0,1),(0,2),(1,0),(2,0),(3,0),
  (0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(1,0),(2,0),
  (3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),
  (13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),
  (23,0),(0,1),(0,2),(1,0),(2,0),(0,1),(1,0),(0,1),(0,2),(0,3),
  (0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),
  (0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(0,20),(0,21),(0,22),(0,23),
  (0,24),(0,25),(0,26),(0,27),(0,28),(0,29),(0,30),(0,31),(0,32),(0,33),
  (0,34),(0,35),(0,36),(0,37),(0,38),(0,39),(0,40),(0,41),(0,42),(0,43),
  (0,44),(0,45),(0,46),(0,47),(0,48),(0,49),(0,50),(0,51),(0,52),(0,53),
  (0,54),(0,55),(1,0),(0,1),(102,104),(99,0),(100,0),(101,0),(98,0),(93,0),
  (93,0),(94,0),(95,0),(96,0),(97,0),(98,0),(99,0),(100,0),(77,0),(77,0),
  (69,0),(17,0)]

theorem interna : borde_de_suma 108013 24580 corta=true := by decide +kernel

theorem grande : borde_de_suma 52733407 12000004 larga=true := by decide +kernel

end CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras
#print axioms CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras.interna
#print axioms CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras.grande
