import CodexBLaEscasezDeClasesNuevas

/- Codex B · R490. Todo bloque suficientemente largo contiene H lugares consecutivos sin clase nueva. Se puede fijar por adelantado la progresión de comienzos de esos tramos. -/
namespace CodexBHayTramosLimpiosDeCualquierLargo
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
open CodexBTodoCicloDejaUnOcho (Pico SinOtros Acotados mayor)
open CodexBNingunaProgresionCabeEnLosCiclos (nunca)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde Repite Arrastra Densa exacto repite arrastra propaga)
open CodexBCopiasEnProgresion (quita)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla ajeno ajusta cubre ocho inicio)
open CodexBRepresentantesFinitos (Finitas)
open CodexBLaPrimeraUveDeCadaClase (Nueva Elegida SinNueva unica elige igual cero destino)
open CodexBHastaDondeHabriaQueLeerLaFila (Basta finitas cierra)
open CodexBLaEscasezDeClasesNuevas (Separa EnTramo Fallan nuevas ciclicas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


variable {P : ℕ → Prop}
def Tramo (P : ℕ → Prop) (a H : ℕ) := ∀ i<H, P (a+i)

theorem adopta (p : Separa P) (r H M : ℕ) (u : H≤M)
    (v : 3*(18*M+1)<10^q) (l : 24*q≤n) :
    ∃ i<32^n, Tramo P (r+M*i) H := by
  classical
  by_contra! t
  have e : ∀ i, ∃ j, i<32^n → j<H ∧ ¬P (r+M*i+j) := by
    intro i
    by_cases h : i<32^n
    · have f := t i h
      unfold Tramo at f
      push Not at f
      obtain ⟨j,a,b⟩ := f
      exact ⟨j,fun _=>⟨a,b⟩⟩
    exact ⟨0,fun g=>(h g).elim⟩
  choose j g using e
  let f := fun i=>r+M*i+j i
  let C := (range (32^n)).image f
  have orden : ∀ i k, i<32^n → i<k → f i<r+M*k := by
    intro i k b a
    have t := (g i b).1
    have w := Nat.mul_le_mul_left M (show i+1≤k from a)
    rw [Nat.mul_succ] at w
    unfold f
    omega
  have b : Fallan P C := by
    intro x h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact (g i (mem_range.mp a)).2
  have a : EnTramo r (32^n*M) C := by
    intro x h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    rw [mul_comm (32^n)]
    exact ⟨by unfold f;omega,orden i _ (mem_range.mp m) (mem_range.mp m)⟩
  have k : Set.InjOn f ↑(range (32^n)) := by
    intro i w x y h
    rcases lt_trichotomy i x with d|d|d
    · have z := orden _ _ (mem_range.mp w) d
      unfold f at *
      omega
    · exact d
    have z := orden _ _ (mem_range.mp y) d
    unfold f at *
    omega
  have w := CodexBLaEscasezDeClasesNuevas.cota p b a
  have x := CodexBNingunaProgresionCabeEnLosCiclos.margen v (by omega : 24*(0+q)≤n)
  rw [pow_zero,one_mul] at x
  rw [card_image_of_injOn k,card_range] at w
  exact x.not_ge w

theorem todos (p : Separa P) (r H M : ℕ) (u : H≤M) :
    ∃ i, Tramo P (r+M*i) H := by
  obtain ⟨i,_,t⟩ := adopta p r H M u (Nat.lt_pow_self (by decide : 1<10)) le_rfl
  exact ⟨i,t⟩

theorem lista (p : Separa P) (r H : ℕ) : ∃ i≥r, Tramo P i H := by
  obtain ⟨i,t⟩ := todos p r H H le_rfl
  exact ⟨_,Nat.le_add_right _ _,t⟩

theorem densa (p : Separa P) : Densa P := by
  intro r d h
  obtain ⟨i,t⟩ := todos p r 1 d h
  exact ⟨i,by simpa using t 0 (by decide)⟩

end CodexBHayTramosLimpiosDeCualquierLargo
#print axioms CodexBHayTramosLimpiosDeCualquierLargo.adopta
#print axioms CodexBHayTramosLimpiosDeCualquierLargo.todos
#print axioms CodexBHayTramosLimpiosDeCualquierLargo.lista
#print axioms CodexBHayTramosLimpiosDeCualquierLargo.densa
