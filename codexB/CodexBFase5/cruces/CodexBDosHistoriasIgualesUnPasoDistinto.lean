import CodexBLaInduccionQueFaltaEnLaFila

/- Codex B · R492. Si hay infinitas clases, hay dos historias iguales de cualquier longitud, iguales también en cualquier módulo fijado, con veredictos opuestos al paso siguiente. -/
namespace CodexBDosHistoriasIgualesUnPasoDistinto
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
open CodexBLaInduccionQueFaltaEnLaFila (Induccion Prolonga sigue criterio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


variable {P : ℕ → Prop}
def Regla (P : ℕ → Prop) (r H M : ℕ) :=
  ∀ i≥r, ∀ j≥r, i≡j [MOD M] → (∀ d<H, P (i+d) ↔ P (j+d)) →
    (P (i+H) ↔ P (j+H))
def Memoria (P : ℕ → Prop) := ∃ r H M, 0<M ∧ Regla P r H M

theorem ensayo (p : Separa P) (i H : ℕ) (l : 0<M) :
    ∃ j≥i, i≡j [MOD M] ∧ Tramo P j (H+1) := by
  have v : H+1≤M*(H+1) := Nat.le_mul_of_pos_left _ l
  obtain ⟨k,t⟩ := CodexBHayTramosLimpiosDeCualquierLargo.todos p i _ _ v
  refine ⟨_,Nat.le_add_right _ _,?_,t⟩
  rw [mul_assoc]
  exact (Nat.add_mul_mod_self_left ..).symm

theorem basta (p : Separa P) (l : 0<M) (g : Regla P r H M) : Prolonga P r H := by
  intro i u v
  obtain ⟨j,t,e,w⟩ := ensayo p i H l
  exact (g i u j (u.trans t) e (fun d h=>iff_of_true (v d h) (w d (by omega)))).mpr
    (w H (by omega))

theorem caracterizacion (p : Separa P) : Memoria P ↔ Desde P := by
  constructor
  · rintro ⟨r,H,M,l,g⟩
    exact (criterio p).mp ⟨r,H,basta p l g⟩
  rintro ⟨r,f⟩
  exact ⟨r,1,1,by decide,fun i u j t _ _=>iff_of_true (f _ (by omega)) (f _ (by omega))⟩

theorem contraste (p : Separa P) (v : ¬Desde P) (r H : ℕ) (l : 0<M) :
    ∃ i≥r, ∃ j>i, i≡j [MOD M] ∧ Tramo P i H ∧ Tramo P j H ∧ ¬P (i+H) ∧ P (j+H) := by
  have t : ¬Prolonga P r H := fun w=>v ((criterio p).mp ⟨r,H,w⟩)
  unfold Prolonga at t
  push Not at t
  obtain ⟨i,u,g,f⟩ := t
  obtain ⟨j,d,e,y⟩ := ensayo p i H l
  have z := y H (Nat.lt_succ_self _)
  have w : i≠j := by rintro rfl;exact f z
  exact ⟨i,u,j,by omega,e,g,fun h t=>y h (by omega),f,z⟩

theorem posible (p : viajero a) (b h : ℕ) :
    Finitas ↔ Memoria (SinNueva a b h) :=
  (finitas p b h).trans (caracterizacion (nuevas a b h)).symm

theorem dos (p : viajero a) (f : ¬Finitas) (b h r H : ℕ) (l : 0<M) :
    ∃ i≥r, ∃ j>i, i≡j [MOD M] ∧
      Tramo (SinNueva a b h) i H ∧ Tramo (SinNueva a b h) j H ∧
      Nueva a b h (i+H) ∧ SinNueva a b h (j+H) := by
  obtain ⟨i,u,j,t,e,g,w,v,y⟩ := contraste (nuevas a b h)
    (fun q=>f ((finitas p b h).mpr q)) r H l
  exact ⟨i,u,j,t,e,g,w,not_not.mp v,y⟩

end CodexBDosHistoriasIgualesUnPasoDistinto
#print axioms CodexBDosHistoriasIgualesUnPasoDistinto.ensayo
#print axioms CodexBDosHistoriasIgualesUnPasoDistinto.basta
#print axioms CodexBDosHistoriasIgualesUnPasoDistinto.caracterizacion
#print axioms CodexBDosHistoriasIgualesUnPasoDistinto.contraste
#print axioms CodexBDosHistoriasIgualesUnPasoDistinto.posible
#print axioms CodexBDosHistoriasIgualesUnPasoDistinto.dos
