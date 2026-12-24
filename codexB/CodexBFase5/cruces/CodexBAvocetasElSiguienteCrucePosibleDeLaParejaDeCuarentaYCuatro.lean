import CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas

/- Codex B · R1718 · Avocetas. Para la pareja final, dos comparaciones de potencias eligen la espera de uno, dos o tres. Se alcanza el máximo tres. -/
namespace CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste corto consigue)
open CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas (subida bajada corta)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior inferior cabe)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante atras antes)
open CodexBAvocetasLasTresFormasDeVolverAlIntervalo (entra disjuntos uno dos combinado)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla tres opciones unico)
open CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita (algun_paso semilla)
open CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos (quita anterior)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (inicial cubre frecuente)
open CodexBAvocetasLasTresFranjasQueDeterminanLaEspera (Bandas bandas entre)
open CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados (Repite veces_en primera ultima centro)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo mayor alcanza necesario)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (vuelve por_debajo exacto)
open CodexBAvocetasDosPausasSeparadasPorDos (Doble valor)
open CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo (octavo no_igual doble ajuste_ocho ocho_once)
open CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo (proxima mejor repiten)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Faltan Orden)
open CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas (tarde)
open CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente (MenosDelDoble umbral intervalo franja)
open CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos (retorno)
open CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas (Todas plazo realizables)
open CodexBAvocetasLaProgresionQueContieneLaUltimaPareja (orden)
open CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes (Calendario fecha)

theorem pareja : Ancho (umbral 14 11 8 7) 1 2 1 1 1 := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_⟩ <;>
    norm_num [umbral,inverso,factor]

theorem cabe_par : MenosDelDoble 14 11 8 7 := by unfold MenosDelDoble;decide

theorem exacta (B : ℕ) : Todas 14 11 8 7 B ↔ 3≤B := by
  have g : techo (umbral 14 11 8 7) 1 2 1 1 1=3 := by norm_num [techo,umbral,factor,inverso]
  rw [plazo orden cabe_par pareja,g]

def siguiente (i : ℕ) := if 4*fase (8+i)≤3 then 2 else if 243<256*fase (8+i) then 1 else 3

theorem regla_corta (g : Calendario i) :
    Calendario (i+siguiente i) ∧ ∀j,0<j → j<siguiente i → ¬Calendario (i+j) := by
  have t := retorno orden cabe_par pareja (fecha.mpr g)
  have f : espera (umbral 14 11 8 7) 1 2 1 1 1 (8+i)=siguiente i := by
    unfold espera siguiente
    norm_num [umbral,factor,inverso]
    split_ifs <;> first | rfl | linarith
  rw [f] at t
  exact ⟨fecha.mp t.2.1,fun _ u v a=>t.2.2.1 _ u v (fecha.mpr a)⟩

end CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro
#print axioms CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro.pareja
#print axioms CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro.cabe_par
#print axioms CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro.exacta
#print axioms CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro.regla_corta
