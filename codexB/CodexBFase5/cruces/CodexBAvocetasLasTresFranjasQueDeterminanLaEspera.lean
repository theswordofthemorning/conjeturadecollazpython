import CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos

/- Codex B · R1711 · Avocetas. El intervalo de partida se corta en dos franjas no vacías y una central posiblemente vacía. Los dos puntos de corte son racionales. -/
namespace CodexBAvocetasLasTresFranjasQueDeterminanLaEspera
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
open CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita (algun_paso semilla)
open CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos (quita anterior)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (inicial cubre frecuente)

def Bandas (α β : ℚ) (a r b s : ℕ) :=
  α<β/factor a r ∧ β/factor a r≤α*inverso b s ∧ α*inverso b s<β

theorem bandas (h : Intervalo α β) (z : Ancho α β a r b s) : Bandas α β a r b s := by
  have u := inferior h
  have p := positiva a r
  have x := (lt_div_iff₀ u).mp z.sube
  have y := (lt_div_iff₀ u).mp z.baja
  have v := (div_le_iff₀ u).mp z.ambos
  rw [mul_comm _ α,←mul_assoc,mul_right_comm] at v
  exact ⟨(lt_div_iff₀ p).mpr (by rw [mul_comm];exact x),
    (div_le_iff₀ p).mpr v,by rw [mul_comm];exact y⟩

theorem entre (h : Intervalo α β) (a r b s : ℕ) :
    β/factor a r<α*inverso b s ↔ β/α<factor a r*inverso b s := by
  rw [div_lt_iff₀ (positiva ..),div_lt_iff₀ (inferior h)]
  ring_nf

theorem separa (h : Intervalo α β) (a r b s : ℕ) :
    α*factor a r<β/inverso b s → factor a r*inverso b s<β/α := by
  intro t
  rw [lt_div_iff₀ (inferior h)]
  have e := (lt_div_iff₀ (show 0< inverso b s by unfold inverso factor;positivity)).mp t
  linarith only [e]

end CodexBAvocetasLasTresFranjasQueDeterminanLaEspera
#print axioms CodexBAvocetasLasTresFranjasQueDeterminanLaEspera.bandas
#print axioms CodexBAvocetasLasTresFranjasQueDeterminanLaEspera.entre
#print axioms CodexBAvocetasLasTresFranjasQueDeterminanLaEspera.separa
