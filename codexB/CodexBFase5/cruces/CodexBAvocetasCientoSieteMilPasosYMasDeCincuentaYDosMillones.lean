import CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio

/- Codex B · R2008 · Avocetas. La misma lista de distancias del núcleo permite 107671 pasos rivales. Con la lista externa se llega a 52646751. La actualización sólo cambia el argumento sobre la suma. -/
namespace CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones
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
open CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes (cuatrocientos certificado censo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (en_el_reloj)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
open CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero (maximo)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro Cita)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio (Proteccion lleva)

theorem base : ¬Escapa 107671 :=
  descarta CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lista (by decide) cuatrocientos certificado

theorem lista (a : conjunto) : ¬Escapa 52646751 :=
  descarta a (by decide) cuatrocientos censo

theorem nucleo : Proteccion 107671 := lleva base

theorem exterior (a : conjunto) : Proteccion 52646751 := lleva (lista a)

end CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones
#print axioms CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones.base
#print axioms CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones.lista
#print axioms CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones.nucleo
#print axioms CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones.exterior
