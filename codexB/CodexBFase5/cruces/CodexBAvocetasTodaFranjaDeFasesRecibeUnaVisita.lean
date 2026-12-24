import CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos

/- Codex B · R1706 · Avocetas. Desde la fase uno, repetir el factor descendente hasta alcanzar el extremo superior deja la fase estrictamente por encima del inferior. -/
namespace CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste corto consigue)
open CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas (subida bajada corta)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior inferior cabe)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante atras antes)
open CodexBAvocetasLasTresFormasDeVolverAlIntervalo (entra disjuntos uno dos combinado)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla tres opciones unico)

theorem algun_paso (h : Intervalo α β) (z : Ancho α β a r b s) :
    ∃n,1/inverso b s^n≤β := by
  have q := (multiplica z.par).2
  have e := (inferior h).trans h.2.1
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt (1/β) q
  have w := zero_lt_one.trans q
  rw [div_lt_iff₀ e,mul_comm _ β] at l
  exact ⟨n,(div_le_iff₀ (pow_pos w n)).mpr l.le⟩

theorem semilla (h : Intervalo α β) (z : Ancho α β a r b s) :
    ∃i,Dentro α β i := by
  have p : 0< inverso b s := zero_lt_one.trans (multiplica z.par).2
  have y := algun_paso h z
  let n := Nat.find y
  have u : 1/inverso b s^n≤β := Nat.find_spec y
  have l : α<1/inverso b s^n := by
    by_cases g : n=0
    · rw [g,pow_zero,div_one]
      exact h.2.1.trans_le h.2.2
    have w : β<1/inverso b s^(n-1) :=
      lt_of_not_ge (Nat.find_min y (show n-1<n by omega))
    have q := (lt_div_iff₀ (inferior h)).mp z.baja
    rw [mul_comm] at q
    have f := (lt_div_iff₀ p).mpr (q.trans w)
    rw [div_div,←pow_succ,Nat.sub_add_cancel (by omega : 1≤n)] at f
    exact f
  have f : 1/inverso b s^n=factor (b*n) (s*n) := by
    rw [veces,inverso,inv_pow,one_div,inv_inv]
  rw [f] at u l
  have e := unica (h.1.trans_lt l) (u.trans h.2.2)
  exact ⟨b*n,by rw [Dentro,fase,e];exact ⟨l,u⟩⟩

end CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita
#print axioms CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita.algun_paso
#print axioms CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita.semilla
