import CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados

/- Codex B · R1713 · Avocetas. La mayor espera se alcanza tantas veces como se quiera. Sólo es la suma si la amplitud es estrictamente menor que el producto de los factores. -/
namespace CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza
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

def techo (α β : ℚ) (a r b s : ℕ) :=
  if β/α<factor a r*inverso b s then a+b else max a b

theorem mayor (h : Intervalo α β) (a r b s i : ℕ) :
    espera α β a r b s i≤techo α β a r b s := by
  unfold espera techo
  split_ifs <;> first | omega | skip
  rename_i p q w
  have x := (div_lt_iff₀ (positiva ..)).mpr (lt_of_not_ge p)
  have y := x.trans_le (le_of_not_gt q)
  exact (w ((entre h ..).mp y)).elim

theorem alcanza (h : Intervalo α β) (z : Ancho α β a r b s) :
    Repite α β (techo α β a r b s) := by
  unfold techo
  split
  next v => exact centro h z v
  next =>
    rcases le_total a b with l|l
    · rw [max_eq_right l]
      exact ultima h z
    rw [max_eq_left l]
    exact primera h z

theorem necesario (h : Intervalo α β) (z : Ancho α β a r b s)
    (g : ∀n,∃i,n≤ i ∧ i<n+B ∧ Dentro α β i) : techo α β a r b s≤B := by
  obtain ⟨_,_,v⟩ := alcanza h z
  obtain ⟨i,_,_,_,t⟩ := v 0
  obtain ⟨j,l,u,p⟩ := g (i+1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i≤j by omega)
  exact le_of_not_gt fun e=>t.2.2 k (by omega) (by omega) p

end CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza
#print axioms CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.mayor
#print axioms CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.alcanza
#print axioms CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.necesario
