import CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo

/- Codex B · R1716 · Avocetas. Cualquier bloque de once posiciones incluye una oportunidad de cambio de un octavo. Hay esperas de once y de ocho tan tarde como se quiera. -/
namespace CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo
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

theorem proxima (h : Doble i) :
    let j := if 2048*fase i≤729 then 8 else 11
    Doble (i+j) ∧ ∀l,0<l → l<j → ¬Doble (i+l) := by
  have g := regla octavo ajuste_ocho ((doble i).mp h)
  rw [ocho_once] at g
  exact ⟨(doble _).mpr g.2.1,fun l p q t=>g.2.2 l p q ((doble _).mp t)⟩

theorem mejor (B : ℕ) : (∀n,∃i,n≤ i ∧ i<n+B ∧ Doble i) ↔ 11≤B := by
  have f : techo (1/3) (3/8) 8 5 11 7=11 := by norm_num [techo,inverso,factor]
  simp only [doble,exacto octavo ajuste_ocho,f]

theorem repiten : Repite (1/3) (3/8) 8 ∧ Repite (1/3) (3/8) 11 :=
  ⟨primera octavo ajuste_ocho,ultima octavo ajuste_ocho⟩

end CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo
#print axioms CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo.proxima
#print axioms CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo.mejor
#print axioms CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo.repiten
