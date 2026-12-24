import CodexBHastaDondeHabriaQueLeerLaFila

/- Codex B · R489. Cualquier tramo de 32^n lugares de la fila contiene a lo sumo 57 por 29^n primeros representantes. La misma cota rige para los sitios ausentes. -/
namespace CodexBLaEscasezDeClasesNuevas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def Separa (P : ℕ → Prop) := ∀ k i j, ¬P i → ¬P j →
  iterar k (pico i) = iterar k (pico j) → i=j

def EnTramo (r M : ℕ) (C : Finset ℕ) := ∀ i∈C, r ≤ i ∧ i<r+M
def Fallan (P : ℕ → Prop) (C : Finset ℕ) := ∀ i∈C, ¬P i

theorem fila_iny : Function.Injective pico := by
  intro i j e
  unfold pico at e
  omega

theorem nuevas (a b h : ℕ) : Separa (SinNueva a b h) := by
  intro k i j u v w
  exact unica (not_not.mp u) (not_not.mp v) ((CodexBIdentidad.shortcut ..).mpr ⟨k,k,w⟩)

theorem ciclicas (p : viajero a) (b h : ℕ) : Separa (Acierta a b h) := by
  intro k i j u v w
  rw [exacto p,not_not] at u v
  exact fila_iny (invierte u v w)

theorem caja (g : EnTramo r (32^n*m) C) :
    CodexBUnaCajaEnCualquierAltura.Caja (pico r) (18*m) n (C.image pico) := by
  intro x h
  obtain ⟨i,l,rfl⟩ := mem_image.mp h
  have t := g i l
  unfold pico
  rw [mul_left_comm (32^n) 18]
  omega

theorem cota {P : ℕ → Prop} (p : Separa P) (e : Fallan P C)
    (g : EnTramo r (32^n*m) C) : #C≤3*29^n*(18*m+1) := by
  have q := CodexBCuantosDestinosEnCincoN.recta (caja g)
  rw [image_image] at q
  have t : Set.InjOn (iterar (5*n) ∘ pico) ↑C :=
    fun i h j l v=>p _ _ _ (e i h) (e j l) v
  rwa [card_image_of_injOn t] at q

theorem intervalo {P : ℕ → Prop} (p : Separa P) (e : Fallan P C)
    (g : EnTramo r (32^n) C) : #C≤57*29^n := by
  have t := cota p e (show EnTramo r (32^n*1) C by simpa using g)
  exact t.trans (by ring_nf;exact le_rfl)

theorem cifras {P : ℕ → Prop} (p : Separa P) (e : Fallan P C)
    (g : EnTramo r (32^n) C) (l : 24*(L+2)≤n) : 10^L*#C<32^n := by
  have t := cota p e (show EnTramo r (32^n*1) C by simpa using g)
  exact (Nat.mul_le_mul_left _ t).trans_lt
    (CodexBNingunaProgresionCabeEnLosCiclos.margen (by decide) l)

end CodexBLaEscasezDeClasesNuevas
#print axioms CodexBLaEscasezDeClasesNuevas.fila_iny
#print axioms CodexBLaEscasezDeClasesNuevas.nuevas
#print axioms CodexBLaEscasezDeClasesNuevas.ciclicas
#print axioms CodexBLaEscasezDeClasesNuevas.caja
#print axioms CodexBLaEscasezDeClasesNuevas.cota
#print axioms CodexBLaEscasezDeClasesNuevas.intervalo
#print axioms CodexBLaEscasezDeClasesNuevas.cifras
