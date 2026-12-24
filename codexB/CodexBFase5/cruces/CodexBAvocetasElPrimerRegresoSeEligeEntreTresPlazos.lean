import CodexBAvocetasLasTresFormasDeVolverAlIntervalo

/- Codex B · R1705 · Avocetas. La fase actual decide el primer retorno entre los dos plazos y su suma. Una misma pareja de fracciones sirve para todas las visitas al intervalo. -/
namespace CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos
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

def Regreso (α β : ℚ) (i j : ℕ) :=
  0<j ∧ Dentro α β (i+j) ∧ ∀k,0<k → k<j → ¬Dentro α β (i+k)

def espera (α β : ℚ) (a r b s i : ℕ) :=
  if fase i*factor a r≤β then a else if α*inverso b s<fase i then b else a+b

theorem regla (h : Intervalo α β) (z : Ancho α β a r b s) (t : Dentro α β i) :
    Regreso α β i (espera α β a r b s i) := by
  have l := z.par.izquierda
  have u := z.par.derecha
  unfold espera
  split
  next g =>
    refine ⟨l,uno h z t g,?_⟩
    intro k p q e
    rcases antes h z t e p (by omega) with y|y
    · exact q.not_ge y.1
    exact y.2.not_ge (disjuntos h z g)
  next g =>
    split
    next v =>
      refine ⟨u,dos h z t v,?_⟩
      intro k p q e
      rcases antes h z t e p (by omega) with y|y
      · exact g y.2
      exact q.not_ge y.1
    next v =>
      refine ⟨by omega,combinado h z (lt_of_not_ge g) (le_of_not_gt v),?_⟩
      intro k p q e
      rcases antes h z t e p q with y|y
      · exact g y.2
      exact v y.2

theorem opciones (α β : ℚ) (a r b s i : ℕ) :
    espera α β a r b s i=a ∨ espera α β a r b s i=b ∨ espera α β a r b s i=a+b := by
  unfold espera
  split_ifs <;> simp

theorem tres (h : Intervalo α β) :
    ∃a r b s,Ancho α β a r b s ∧ ∀i,Dentro α β i →
      Regreso α β i (espera α β a r b s i) := by
  obtain ⟨a,r,b,s,z⟩ := superior h
  exact ⟨a,r,b,s,z,fun _ t=>regla h z t⟩

theorem unico (h : Regreso α β i j) (z : Regreso α β i k) : j=k := by
  rcases lt_trichotomy j k with l|l|l
  · exact (z.2.2 _ h.1 l h.2.1).elim
  · exact l
  exact (h.2.2 _ z.1 l z.2.1).elim

end CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos
#print axioms CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos.regla
#print axioms CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos.opciones
#print axioms CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos.tres
#print axioms CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos.unico
