import CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos

/- Codex B · R1708 · Avocetas. Cada bloque consecutivo de largo igual a la suma de las dos fechas contiene al menos un índice en el intervalo, sin excluir el bloque inicial. -/
namespace CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial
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

theorem inicial (h : Intervalo α β) (z : Ancho α β a r b s) :
    ∃i<a+b,Dentro α β i := by
  classical
  have v := semilla h z
  let i := Nat.find v
  have u : Dentro α β i := Nat.find_spec v
  refine ⟨i,lt_of_not_ge fun g=>?_,u⟩
  obtain ⟨j,l,t,e⟩ := anterior h z u g
  exact Nat.find_min v (show i-j< i by omega) e

theorem cubre (h : Intervalo α β) (z : Ancho α β a r b s) (n : ℕ) :
    ∃i,n≤ i ∧ i<n+(a+b) ∧ Dentro α β i := by
  induction n with
  | zero =>
    obtain ⟨i,l,u⟩ := inicial h z
    exact ⟨i,Nat.zero_le _,by omega,u⟩
  | succ n ih =>
    obtain ⟨i,l,t,u⟩ := ih
    rcases lt_or_eq_of_le l with g|g
    · exact ⟨i,by omega,by omega,u⟩
    obtain ⟨p,q,_⟩ := regla h z u
    have w := opciones α β a r b s i
    exact ⟨i+espera α β a r b s i,by omega,by omega,q⟩

theorem frecuente (h : Intervalo α β) :
    ∃B>0,∀n,∃i,n≤ i ∧ i<n+B ∧ Dentro α β i := by
  obtain ⟨a,r,b,s,z⟩ := superior h
  exact ⟨a+b,by have := z.par.izquierda;omega,cubre h z⟩

end CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial
#print axioms CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.inicial
#print axioms CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.cubre
#print axioms CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.frecuente
