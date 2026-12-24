import CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras

/- Codex B · R2019 · Avocetas. El ajuste de la suma da 108013 pasos sin premisas externas y 52733407 con los dos millones de distancias. La frontera es la de esta desigualdad, sin afirmar que sea el plazo máximo real. -/
namespace CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes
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
open CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras (corta larga interna grande)

theorem uno_exacto (K : ℕ) : Test K 24580 ↔ K≤108013 := frontera interna K

theorem dos_exacto (K : ℕ) : Test K 12000004 ↔ K≤52733407 := frontera grande K

theorem protegido : Proteccion 108013 :=
  lleva (falla CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lista (by decide) (confirma interna).1)

theorem protegido_externo (h : conjunto) : Proteccion 52733407 :=
  lleva (falla h (by decide) (confirma grande).1)

end CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes
#print axioms CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.uno_exacto
#print axioms CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.dos_exacto
#print axioms CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.protegido
#print axioms CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.protegido_externo
