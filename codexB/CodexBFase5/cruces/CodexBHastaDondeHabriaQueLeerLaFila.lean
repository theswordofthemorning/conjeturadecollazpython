import CodexBLaPrimeraUveDeCadaClase

/- Codex B · R488. El día en que se pruebe una cota para las primeras apariciones bastará comprobar un prefijo explícito. Todas las posiciones del prefijo son enteros fijos e independientes del padre. -/
namespace CodexBHastaDondeHabriaQueLeerLaFila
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def Basta (a b h N : ℕ) := ∀ n≥N, SinNueva a b h n

theorem tramo (p : viajero a) (b h M : ℕ) :
    ∃ N : ℕ, ∀ x, 0<x → x≤M → ∃ n<N, Elegida a b h x n := by
  induction M with
  | zero => exact ⟨0,fun x u l=>by omega⟩
  | succ M ih =>
    obtain ⟨N,v⟩ := ih
    obtain ⟨j,t⟩ := elige p b h (by omega : 0<M+1)
    refine ⟨max N (j+1),fun x u l=>?_⟩
    rcases lt_or_eq_of_le l with f|rfl
    · obtain ⟨n,k,w⟩ := v x u (by omega)
      exact ⟨n,by omega,w⟩
    exact ⟨j,by omega,t⟩

theorem cotas (p : viajero a) (b h : ℕ) (f : Finitas) :
    Desde (SinNueva a b h) := by
  obtain ⟨M,u⟩ := f
  obtain ⟨N,t⟩ := tramo p b h M
  refine ⟨N,fun n l v=>?_⟩
  obtain ⟨x,r,g,e⟩ := u (pico n) (by unfold pico;omega)
  obtain ⟨j,q,w⟩ := t x r g
  have := unica v w.1 (identicos_trans e w.2)
  omega

theorem cierra (p : viajero a) (f : Basta a b h N) (l : 0<x) :
    ∃ n<N, Elegida a b h x n := by
  obtain ⟨n,u⟩ := elige p b h l
  exact ⟨n,lt_of_not_ge (fun t=>f n t u.1),u⟩

theorem terminal (p : viajero a) (f : Basta a b h N) :
    ∀ x, 0<x → ∃ y, 0<y ∧ y≤pico N ∧ Identicos x y := by
  intro x l
  obtain ⟨n,u,w⟩ := cierra p f l
  exact ⟨pico n,by unfold pico;omega,by unfold pico;omega,w.2⟩

theorem finitas (p : viajero a) (b h : ℕ) :
    Finitas ↔ Desde (SinNueva a b h) := by
  refine ⟨cotas p b h,?_⟩
  rintro ⟨N,w⟩
  exact ⟨_,terminal p w⟩

theorem decision (p : viajero a) (f : Basta a b h N) :
    Collatz ↔ ∀ n<N, LlegaA1 (pico n) := by
  refine ⟨fun c n _=>c _ (by unfold pico;omega),fun w x l=>?_⟩
  obtain ⟨n,u,t⟩ := cierra p f l
  exact (llega_a_1_iff _).mpr (identicos_trans t.2 ((llega_a_1_iff _).mp (w n u)))

theorem signo (p : viajero a) (b h : ℕ) :
    Collatz ↔ Basta a b h 1 := by
  rw [CodexBLaPrimeraUveDeCadaClase.todo p b h]
  exact ⟨fun g n l t=>by have := g n t;omega,
    fun g n t=>by by_contra v;exact g n (by omega) t⟩

end CodexBHastaDondeHabriaQueLeerLaFila
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.tramo
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.cotas
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.cierra
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.terminal
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.finitas
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.decision
#print axioms CodexBHastaDondeHabriaQueLeerLaFila.signo
