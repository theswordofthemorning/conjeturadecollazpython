import CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia

/- Codex B · R1923 · Avocetas. La misma lista finita de distancias excluye al rival en todas las guías de cualquier largo, siempre que el reloj rival no supere el propio y esté bajo el horizonte derivado de la lista. -/
namespace CodexBAvocetasSinAcotarElLargoDeLaGuia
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

def Descartadas (J : ℕ) := ∀j≤J,j%6=4 → ¬Falla j

theorem barrera (p : Descartadas J) (a : J%6=4) (t : 3*(H-1)<8*(J+6)) :
    ∀j,j%6=4 → 8*j≤3*(H-1) → ¬Falla j :=
  fun j u c=>p j (by omega) u

theorem guia (p : Descartadas J) (a : J%6=4) (t : 3*(H-1)<8*(J+6)) :
    Dura H := suficiente (barrera p a t)

theorem sin_busca (p : Descartadas J) (a : J%6=4) (t : 3*(H-1)<8*(J+6))
    (v : Ras d n) (b : K≤d) (l : K≤H) : ¬Busca n d K := by
  intro r
  obtain ⟨L,j,u,_,c,h⟩ := visita v b r
  exact barrera p a t j h.1 (by omega) ⟨L,h⟩

theorem sin_cita (p : Descartadas J) (a : J%6=4) (t : 3*(H-1)<8*(J+6))
    (v : Ras d n) (b : K≤d) (l : K≤H) : ¬Realiza n d K :=
  fun r=>sin_busca p a t v b l (recorta (esencial v) b r)

theorem comun (p : Descartadas J) (a : J%6=4) (t : 3*(H-1)<8*(J+6))
    (l : K≤H) (D r : ℕ) :
    CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.Comun D K r ↔
      CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.periodo D K∣r :=
  CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.resultado (guia p a t) l

end CodexBAvocetasSinAcotarElLargoDeLaGuia
#print axioms CodexBAvocetasSinAcotarElLargoDeLaGuia.barrera
#print axioms CodexBAvocetasSinAcotarElLargoDeLaGuia.guia
#print axioms CodexBAvocetasSinAcotarElLargoDeLaGuia.sin_busca
#print axioms CodexBAvocetasSinAcotarElLargoDeLaGuia.sin_cita
#print axioms CodexBAvocetasSinAcotarElLargoDeLaGuia.comun
