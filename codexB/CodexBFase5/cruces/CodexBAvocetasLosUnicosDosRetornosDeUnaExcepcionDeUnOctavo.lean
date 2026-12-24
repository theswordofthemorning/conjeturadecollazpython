import CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque

/- Codex B · R1715 · Avocetas. Los puntos donde cabe el cambio de la franja de un octavo forman una visita a la banda inferior. Hay dos retardos posibles, ocho y once. -/
namespace CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo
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

theorem octavo : Intervalo (1/3) (3/8) := by norm_num [Intervalo]

theorem no_igual (i : ℕ) : fase i≠3/8 := by
  intro e
  rw [fase,factor,div_eq_div_iff (by positivity) (by norm_num)] at e
  have f : 2^(i+3)=3^(minimo i+1) := by
    rw [pow_add,pow_succ' 3,show (2:ℕ)^3=8 by decide]
    exact_mod_cast e
  exact distinta (i+2) _ f

theorem doble (i : ℕ) : Doble i ↔ Dentro (1/3) (3/8) i := by
  obtain ⟨n,_,h⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe i
  have t := h i le_rfl
  have e : CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.inversa i n=fase i := by
    rw [CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.inversa,t,fase,factor]
  rw [valor t,e,Dentro,and_iff_right (rango i).1,le_iff_lt_or_eq,or_iff_left (no_igual i)]
  constructor <;> intro g <;> linarith only [g]

theorem ajuste_ocho : Ancho (1/3) (3/8) 8 5 11 7 := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_⟩ <;>
    norm_num [factor,inverso]

theorem ocho_once (i : ℕ) :
    espera (1/3) (3/8) 8 5 11 7 i=if 2048*fase i≤729 then 8 else 11 := by
  unfold espera
  norm_num [factor,inverso]
  split_ifs <;> first | rfl | linarith

end CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo
#print axioms CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.octavo
#print axioms CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.no_igual
#print axioms CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.doble
#print axioms CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.ajuste_ocho
#print axioms CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.ocho_once
