import CodexBAUnaHoraTodosLosDestinos

/- Codex B · R480. Las candidatas de una subfamilia sólo pueden estar en tres conjuntos aritméticos explícitos. -/
namespace CodexBLosTresLugaresDeUnaCandidata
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def DosRamas (z : ℕ) := z%9=2 ∨ z%9=8
def Sitio (a b h z : ℕ) := DosRamas z ∨ (Banda a b h z ∧ z%3≠0) ∨
  ∃ x, Banda a b h x ∧ x%3=0 ∧ T x=z
def Dentro (a b h : ℕ) (S : Finset ℕ) := ∀ x∈S, Banda a b h x

theorem impar (p : viajero x) : x%2=1 := by
  have v := CodexBNudoDeV.cuatro (CodexBEncuentroDieciseis.en p)
  omega

theorem pares (z : ℕ) : T (2*z)=z := by rw [T,ite_eq_left (by omega)];omega

theorem terna (v : DosRamas z) : z%3≠0 ∧ (2*z)%3≠0 ∧
    (2*z/3)%3≠0 ∧ T (2*z/3)=z ∧ 2*z≠2*z/3 := by
  unfold DosRamas at v
  rw [T,ite_eq_right (by omega)]
  omega

theorem fuerza (p : x%3≠0) (q : y%3≠0) (e : T x=T y) (d : x≠y) :
    DosRamas (T x) := by
  unfold DosRamas T at *
  split_ifs at * <;> omega

theorem semilla (p : viajero a) (q : Dentro a b h S)
    (u : x∈puntos S k) (r : x%3=0) : Banda a b h x := by
  obtain ⟨y,l,i,_,rfl⟩ := antes.mp u
  cases i with
  | zero => rw [iterar];exact q y l
  | succ i => exact (unidad (viaja p (q y l)) (Nat.succ_pos i) r).elim

theorem solo (p : viajero a) (q : Dentro a b h S) (u : z∈candidatos S k) :
    Sitio a b h z := by
  rcases mem_union.mp u with l|l
  · obtain ⟨t,v⟩ := mem_inter.mp l
    obtain ⟨x,w,rfl⟩ := mem_image.mp v
    obtain ⟨y,r,i,_,rfl⟩ := antes.mp w
    refine Or.inr (Or.inl ⟨q _ t,?_⟩)
    rw [←paso]
    exact unidad (viaja p (q y r)) (Nat.succ_pos i)
  obtain ⟨x,r,y,t,d,v,w⟩ := es_bifurca.mp l
  by_cases f : x%3=0
  · exact Or.inr (Or.inr ⟨x,semilla p q r f,f,v⟩)
  by_cases g : y%3=0
  · exact Or.inr (Or.inr ⟨y,semilla p q t g,g,w⟩)
  exact Or.inl (v ▸ fuerza f g (v.trans w.symm) d)

theorem viajan (p : viajero a) (q : Dentro a b h S) : Viajeros S :=
  fun x t=>viaja p (q x t)

theorem general (p : viajero a) (q : Dentro a b h S) (v : z∈uves S) :
    Sitio a b h z ∧ ¬Periodico z := by
  obtain ⟨k,t⟩ := CodexBLasUvesQueYaExistenEnLaVentana.todas.mp v
  have e := (diagnostico (viajan p q)).mp t
  exact ⟨solo p q e.1,e.2⟩

end CodexBLosTresLugaresDeUnaCandidata
#print axioms CodexBLosTresLugaresDeUnaCandidata.impar
#print axioms CodexBLosTresLugaresDeUnaCandidata.pares
#print axioms CodexBLosTresLugaresDeUnaCandidata.terna
#print axioms CodexBLosTresLugaresDeUnaCandidata.fuerza
#print axioms CodexBLosTresLugaresDeUnaCandidata.semilla
#print axioms CodexBLosTresLugaresDeUnaCandidata.solo
#print axioms CodexBLosTresLugaresDeUnaCandidata.viajan
#print axioms CodexBLosTresLugaresDeUnaCandidata.general
