import CodexBAvocetasLasTresFranjasQueDeterminanLaEspera

/- Codex B · R1712 · Avocetas. Los dos plazos básicos vuelven con huecos acotados. Si la franja central tiene longitud positiva, su suma vuelve también con huecos acotados. -/
namespace CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados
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
open CodexBAvocetasLasTresFranjasQueDeterminanLaEspera (Bandas bandas entre)

def Repite (α β : ℚ) (j : ℕ) :=
  ∃D>0,∀n,∃i,n≤ i ∧ i<n+D ∧ Dentro α β i ∧ Regreso α β i j

theorem veces_en (h : Intervalo α β) (z : Ancho α β a r b s)
    (l : α≤γ) (u : γ<δ) (t : δ≤β) (w : ∀i,Dentro γ δ i → espera α β a r b s i=j) :
    Repite α β j := by
  have f : Intervalo γ δ := ⟨h.1.trans l,u,t.trans h.2.2⟩
  obtain ⟨D,p,q⟩ := frecuente f
  refine ⟨D,p,fun n=>?_⟩
  obtain ⟨i,g,y,e⟩ := q n
  have b₁ : Dentro α β i := ⟨l.trans_lt e.1,e.2.trans t⟩
  exact ⟨i,g,y,b₁,by rw [←w i e];exact regla h z b₁⟩

theorem primera (h : Intervalo α β) (z : Ancho α β a r b s) :
    Repite α β a := by
  obtain ⟨x,y,w⟩ := bandas h z
  apply veces_en h z le_rfl x (y.trans w.le)
  intro i t
  exact ite_eq_left ((le_div_iff₀ (positiva ..)).mp t.2)

theorem ultima (h : Intervalo α β) (z : Ancho α β a r b s) :
    Repite α β b := by
  obtain ⟨x,y,w⟩ := bandas h z
  apply veces_en h z (x.le.trans y) w le_rfl
  intro i t
  have f : ¬fase i*factor a r≤β := fun g=>t.1.not_ge (disjuntos h z g)
  rw [espera,ite_eq_right f,ite_eq_left t.1]

theorem centro (h : Intervalo α β) (z : Ancho α β a r b s)
    (v : β/α<factor a r*inverso b s) : Repite α β (a+b) := by
  obtain ⟨x,_,w⟩ := bandas h z
  apply veces_en h z x.le ((entre h a r b s).mpr v) w.le
  intro i t
  have f := (div_lt_iff₀ (positiva ..)).mp t.1
  rw [espera,ite_eq_right f.not_ge,ite_eq_right (not_lt.mpr t.2)]

end CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados
#print axioms CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.veces_en
#print axioms CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.primera
#print axioms CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.ultima
#print axioms CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.centro
