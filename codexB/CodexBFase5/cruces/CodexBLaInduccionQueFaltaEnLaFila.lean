import CodexBHayTramosLimpiosDeCualquierLargo

/- Codex B · R491. Basta prolongar en un sitio toda racha suficientemente tardía de un largo fijo. La existencia de la primera racha está garantizada y acotada. -/
namespace CodexBLaInduccionQueFaltaEnLaFila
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
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo adopta lista densa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


variable {P : ℕ → Prop}
def Prolonga (P : ℕ → Prop) (r H : ℕ) := ∀ i≥r, Tramo P i H → P (i+H)
def Induccion (P : ℕ → Prop) := ∃ r H, Prolonga P r H

theorem sigue (p : Prolonga P r H) (l : r ≤ i) (g : Tramo P i H) :
    ∀ n≥i, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v
    rcases lt_or_ge n (i+H) with u|u
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
      exact g j (by omega)
    have f : Tramo P (n-H) H := by
      intro j t
      exact ih _ (by omega) (by omega)
    simpa only [Nat.sub_add_cancel (show H≤n by omega)] using p _ (by omega) f

theorem fin (p : Separa P) (w : Prolonga P r H)
    (e : 3*(18*H+1)<10^q) (t : 24*q≤k) :
    ∀ n≥r+H*32^k, P n := by
  obtain ⟨i,l,g⟩ := adopta p r H H le_rfl e t
  have u := Nat.mul_le_mul_left H l.le
  exact fun n h=>sigue w (Nat.le_add_right _ _) g n (by omega)

theorem criterio (p : Separa P) : Induccion P ↔ Desde P := by
  constructor
  · rintro ⟨r,H,t⟩
    obtain ⟨i,l,g⟩ := lista p r H
    exact ⟨i,sigue t l g⟩
  rintro ⟨r,h⟩
  exact ⟨r,1,fun i l _=>h _ (by omega)⟩

theorem salto (p : Separa P) : Arrastra P ↔ Desde P :=
  ⟨propaga (densa p),fun g=>arrastra (repite g)⟩

theorem ciclo (p : Separa P) : Repite P ↔ Desde P :=
  ⟨fun g=>(salto p).mp (arrastra g),repite⟩

theorem ocho (p : viajero a) (b h : ℕ) :
    (Finitas ↔ Induccion (SinNueva a b h)) ∧
    (Finitas ↔ Repite (SinNueva a b h)) ∧
    (Finitas ↔ Arrastra (SinNueva a b h)) := by
  rw [finitas p b h,criterio (nuevas a b h),ciclo (nuevas a b h),salto (nuevas a b h)]
  simp

theorem prefijo (p : viajero a) (w : Prolonga (SinNueva a b h) r H)
    (e : 3*(18*H+1)<10^q) (t : 24*q≤k) :
    Collatz ↔ ∀ n<r+H*32^k, LlegaA1 (pico n) :=
  CodexBHastaDondeHabriaQueLeerLaFila.decision p (fin (nuevas a b h) w e t)

theorem corta (p : viajero a) (w : Prolonga (SinNueva a b h) r H)
    (u : r ≤ i) (g : Tramo (SinNueva a b h) i H) :
    Collatz ↔ ∀ n < i, LlegaA1 (pico n) :=
  CodexBHastaDondeHabriaQueLeerLaFila.decision p (sigue w u g)

end CodexBLaInduccionQueFaltaEnLaFila
#print axioms CodexBLaInduccionQueFaltaEnLaFila.sigue
#print axioms CodexBLaInduccionQueFaltaEnLaFila.fin
#print axioms CodexBLaInduccionQueFaltaEnLaFila.criterio
#print axioms CodexBLaInduccionQueFaltaEnLaFila.salto
#print axioms CodexBLaInduccionQueFaltaEnLaFila.ciclo
#print axioms CodexBLaInduccionQueFaltaEnLaFila.ocho
#print axioms CodexBLaInduccionQueFaltaEnLaFila.prefijo
#print axioms CodexBLaInduccionQueFaltaEnLaFila.corta
