import CodexBTodasLasPrimerasUvesDeUnaSubfamilia

/- Codex B · R483. El máximo de un ciclo distinto del trivial tiene dos predecesores impares seguidos en el ciclo. Es 8 módulo 18. -/
namespace CodexBTodoCicloDejaUnOcho
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico)
open CodexBLasUvesQueYaExistenEnLaVentana (vistas tiempo)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElMaximoEnUnaSolaProgresion (serie fila)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste recorre)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBAUnaHoraTodosLosDestinos (Banda espera hora prepara todos siguiente unidad viaja rango)
open CodexBContarAristasEnLugarDeParejas (es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos sale)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas Sitio Dentro impar pares terna fuerza viajan)
open CodexBElMapaUniversalDeUnaSubfamilia (Pareja Visible dentro sincrona realiza)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve Leida lee sincrona_primera)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def Pico (z : ℕ) := Periodico z ∧ ∀ i, iterar i z≤z
def SinOtros := ∀ x, Periodico x → x≤2
def Acotados := ∃ B : ℕ, ∀ x, Periodico x → x≤B

theorem maximo (p : Periodico x) : ∃ z, x≤z ∧ Pico z := by
  obtain ⟨d,l,e⟩ := p
  let f := fun i=>iterar i x
  obtain ⟨k,_,t⟩ := exists_max_image (range d) f ⟨0,mem_range.mpr l⟩
  have h : ∀ i, iterar i x ≤ iterar k x := by
    intro i
    obtain ⟨j,u,r⟩ := CodexBComoSeParteUnaClase.recorta l
      (by rw [iterar,e] : iterar 0 x = iterar d x) i
    rw [←r]
    exact t j (mem_range.mpr u)
  refine ⟨_,by simpa only [iterar] using h 0,adelante ⟨_,l,e⟩ k,fun i=>?_⟩
  rw [←sumar]
  exact h _

theorem anterior (p : Periodico x) : ∃ j, T (iterar j x)=x := by
  obtain ⟨j,l,e⟩ := p
  cases j with
  | zero => omega
  | succ j => exact ⟨j,(paso _ _).symm.trans e⟩

theorem ultimos (g : Pico z) : ∃ x y, x≤z ∧ y≤z ∧ T x=y ∧ T y=z := by
  obtain ⟨i,e⟩ := anterior g.1
  obtain ⟨j,t⟩ := anterior (adelante g.1 i)
  rw [←sumar] at t
  exact ⟨_,_,g.2 (i+j),g.2 i,t,e⟩

theorem forma (g : Pico z) (l : 2<z) : z%18=8 := by
  obtain ⟨x,y,u,t,f,w⟩ := ultimos g
  have v : T z≤z := by simpa only [iterar] using g.2 1
  unfold T at f w v
  split_ifs at * <;> omega

theorem mayor (p : Periodico x) (t : 2<x) :
    ∃ n, x≤18*n+8 ∧ Periodico (18*n+8) := by
  obtain ⟨z,l,g⟩ := maximo p
  have u := forma g (by omega)
  have r : 18*(z/18)+8=z := by omega
  exact ⟨z/18,r.symm ▸ l,by rw [r];exact g.1⟩

theorem cero : SinOtros ↔ ∀ n : ℕ, ¬Periodico (18*n+8) := by
  refine ⟨fun g n h=>by have := g _ h; omega,fun h x p=>?_⟩
  by_contra! t
  obtain ⟨n,_,q⟩ := mayor p t
  exact h n q

theorem finitos : Acotados ↔ ∃ N : ℕ, ∀ n≥N, ¬Periodico (18*n+8) := by
  constructor
  · rintro ⟨B,l⟩
    exact ⟨B,fun n h t=>by have := l _ t;omega⟩
  rintro ⟨N,g⟩
  refine ⟨18*N+8,fun x t=>?_⟩
  by_contra! h
  obtain ⟨n,u,q⟩ := mayor t (by omega)
  exact g n (by omega) q

end CodexBTodoCicloDejaUnOcho
#print axioms CodexBTodoCicloDejaUnOcho.maximo
#print axioms CodexBTodoCicloDejaUnOcho.anterior
#print axioms CodexBTodoCicloDejaUnOcho.ultimos
#print axioms CodexBTodoCicloDejaUnOcho.forma
#print axioms CodexBTodoCicloDejaUnOcho.mayor
#print axioms CodexBTodoCicloDejaUnOcho.cero
#print axioms CodexBTodoCicloDejaUnOcho.finitos
