import CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado

/- Codex B · R1926 · Avocetas. Descartar los dos millones de distancias hasta 11999998 implica la protección de todas las guías frente a 32000011 pasos rivales y el período mínimo común hasta ese horizonte. -/
namespace CodexBAvocetasTreintaYDosMillonesDePasosDelRival
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad avance ultimo tramo valor cero uno siguiente orden)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (Supera separar obliga a_tiempo)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres otra gana recorta esencial)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa fase_mayor)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla suficiente)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival (copia sin_reunion total sin_tope)
open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (cuenta resto respira inversas franja)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (primero menores cola conserva restante)
open CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia (recorta_reloj extrae visita primera)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas barrera guia sin_busca sin_cita comun)
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente coloca)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa Real repetida limite real)

def conjunto := Descartadas 11999998

theorem version (p : conjunto) : Dura 32000011 :=
  guia p (by decide) (by decide)

theorem dibujo (p : conjunto) (h : Ras d n) (l : k≤d) (u : k≤32000011) :
    ¬Cita n d k :=
  fun c=>sin_cita p (by decide) (by decide : 3*(32000011-1)<8*(11999998+6))
    h l u ⟨k,le_rfl,c⟩

theorem periodo (p : conjunto) (l : K≤32000011) (D r : ℕ) :
    CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.Comun D K r ↔
      CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.periodo D K∣r :=
  comun p (by decide) (by decide) l D r

end CodexBAvocetasTreintaYDosMillonesDePasosDelRival
#print axioms CodexBAvocetasTreintaYDosMillonesDePasosDelRival.version
#print axioms CodexBAvocetasTreintaYDosMillonesDePasosDelRival.dibujo
#print axioms CodexBAvocetasTreintaYDosMillonesDePasosDelRival.periodo
