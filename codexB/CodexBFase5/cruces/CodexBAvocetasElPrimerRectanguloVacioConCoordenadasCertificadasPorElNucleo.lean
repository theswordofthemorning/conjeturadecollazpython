import CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo

/- Codex B · R1951 · Avocetas. Sin premisas externas, cualquier largo deja excepciones de pérdida cero hasta 65547 pasos rivales. El período común es el mínimo para todo plazo propio y plazo rival hasta ese límite. -/
namespace CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo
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
open CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo (antes justo bloque lista)

theorem pura : ¬Escapa 65547 :=
  CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.limpio lista (by decide) (by decide)

theorem inversa_libre : CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.Dura 65547 :=
  CodexBAvocetasSinAcotarElLargoDeLaGuia.guia lista (by decide) (by decide)

theorem sin_uniforme : ¬CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita.Plazos 65547 :=
  fun p=>pura ((CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.exacto _).1.mp p)

theorem por_largo (d B : ℕ) :
    ∃n,B<n ∧ CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.Extrema d n ∧
    CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.En d 0 n ∧ ¬CodexBAvocetasLasEsquinasDeLosDosPlazos.Dentro n d 65547 :=
  CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.maximo pura d B

theorem minimo (l : K≤65547) (D p : ℕ) :
    CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.Comun D K p ↔
      CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.periodo D K∣p :=
  CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.resultado inversa_libre l

end CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo
#print axioms CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.pura
#print axioms CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.inversa_libre
#print axioms CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.sin_uniforme
#print axioms CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.por_largo
#print axioms CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.minimo
