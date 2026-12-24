import CodexBNingunaProgresionCabeEnLosCiclos

/- Codex B · R485. La misma fila 18n+8 en todas las subfamilias. Su mapa de primeras V distingue la ausencia y la acotación de los ciclos no triviales. -/
namespace CodexBLaFilaDeLosDieciocho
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def pico (n : ℕ) := 18*n+8
def Acierta (a b h n : ℕ) := Uve a b h (pico n)
def Desde (P : ℕ → Prop) := ∃ B : ℕ, ∀ n≥B, P n
def Repite (P : ℕ → Prop) := ∃ B d : ℕ, 0<d ∧ ∀ n≥B, (P n ↔ P (n+d))
def Arrastra (P : ℕ → Prop) := ∃ B d : ℕ, 0<d ∧ ∀ n≥B, (P (n+d) → P n)
def Densa (P : ℕ → Prop) := ∀ a d : ℕ, 0<d → ∃ i, P (a+d*i)

theorem base (n : ℕ) : DosRamas (pico n) := by unfold DosRamas pico;omega

theorem exacto (p : viajero a) : Acierta a b h n ↔ ¬Periodico (pico n) :=
  CodexBTodasLasPrimerasUvesDeUnaSubfamilia.dos p (base n)

theorem en_todas (p : viajero a) (q : viajero x) :
    Acierta a b h n ↔ Acierta x i j n := (exacto p).trans (exacto q).symm

theorem ciclos (p : viajero a) (b h : ℕ) :
    SinOtros ↔ ∀ n, Acierta a b h n := by
  rw [CodexBTodoCicloDejaUnOcho.cero]
  exact forall_congr' fun _=>(exacto p).symm

theorem acota (p : viajero a) (b h : ℕ) :
    Acotados ↔ Desde (Acierta a b h) := by
  rw [CodexBTodoCicloDejaUnOcho.finitos]
  exact exists_congr fun _=>forall_congr' fun _=>forall_congr' fun _=>(exacto p).symm

theorem densa (p : viajero a) (b h : ℕ) : Densa (Acierta a b h) := by
  intro i d l
  obtain ⟨j,t⟩ := nunca (by positivity : 0<18*d) (pico i)
  exact ⟨j,(exacto p).mpr (by rw [show pico (i+d*j)=pico i+18*d*j by unfold pico;ring];exact t)⟩

theorem repite {P : ℕ → Prop} (g : Desde P) : Repite P := by
  obtain ⟨B,t⟩ := g
  exact ⟨B,1,by decide,fun n u=>iff_of_true (t _ u) (t _ (by omega))⟩

theorem arrastra {P : ℕ → Prop} (g : Repite P) : Arrastra P := by
  obtain ⟨B,d,l,t⟩ := g
  exact ⟨B,d,l,fun n u=>(t n u).mpr⟩

theorem propaga {P : ℕ → Prop} (g : Densa P) (q : Arrastra P) : Desde P := by
  obtain ⟨B,d,l,t⟩ := q
  refine ⟨B,fun n u=>?_⟩
  obtain ⟨i,e⟩ := g n d l
  induction i with
  | zero => simpa using e
  | succ i ih =>
    rw [Nat.mul_succ,←add_assoc] at e
    exact ih (t _ (by omega) e)

theorem repeticion (p : viajero a) (b h : ℕ) :
    (Acotados ↔ Repite (Acierta a b h)) ∧ (Acotados ↔ Arrastra (Acierta a b h)) := by
  rw [acota p b h]
  exact ⟨⟨repite,fun v=>propaga (densa p b h) (arrastra v)⟩,
    ⟨fun e=>arrastra (repite e),propaga (densa p b h)⟩⟩

end CodexBLaFilaDeLosDieciocho
#print axioms CodexBLaFilaDeLosDieciocho.base
#print axioms CodexBLaFilaDeLosDieciocho.exacto
#print axioms CodexBLaFilaDeLosDieciocho.en_todas
#print axioms CodexBLaFilaDeLosDieciocho.ciclos
#print axioms CodexBLaFilaDeLosDieciocho.acota
#print axioms CodexBLaFilaDeLosDieciocho.densa
#print axioms CodexBLaFilaDeLosDieciocho.repite
#print axioms CodexBLaFilaDeLosDieciocho.arrastra
#print axioms CodexBLaFilaDeLosDieciocho.propaga
#print axioms CodexBLaFilaDeLosDieciocho.repeticion
