import CodexBTodaClaseTieneUnaUveDelOcho

/- Codex B · R487. En la fila 18n+8 queda exactamente una primera V por clase al conservar la menor posición que realmente es una V. -/
namespace CodexBLaPrimeraUveDeCadaClase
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


open scoped Classical
def Nueva (a b h n : ℕ) := Acierta a b h n ∧
  ∀ m<n, Acierta a b h m → ¬Identicos (pico m) (pico n)
def Elegida (a b h x n : ℕ) := Nueva a b h n ∧ Identicos x (pico n)
def SinNueva (a b h n : ℕ) := ¬Nueva a b h n

theorem unica (f : Nueva a b h i) (g : Nueva a b h j)
    (e : Identicos (pico i) (pico j)) : i=j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (g.2 i t f.1 e).elim
  · exact t
  exact (f.2 j t g.1 (identicos_symm e)).elim

theorem elige (p : viajero a) (b h : ℕ) (l : 0<x) :
    ∃ n, Elegida a b h x n := by
  have w := cubre p b h l
  obtain ⟨v,e⟩ := Nat.find_spec w
  exact ⟨Nat.find w,⟨v,fun m t r f=>Nat.find_min w t
    ⟨r,identicos_trans e (identicos_symm f)⟩⟩,e⟩

theorem igual (p : Elegida a b h x i) (q : Elegida a b h y j) :
    Identicos x y ↔ i=j := by
  refine ⟨fun e=>unica p.1 q.1 (identicos_trans (identicos_symm p.2)
    (identicos_trans e q.2)),?_⟩
  rintro rfl
  exact identicos_trans p.2 (identicos_symm q.2)

theorem cero (p : viajero a) (b h : ℕ) : Elegida a b h 1 0 :=
  ⟨⟨inicio p b h,fun m t=>by omega⟩,identicos_symm ocho⟩

theorem destino (p : viajero a) (w : Elegida a b h x n) : LlegaA1 x ↔ n=0 :=
  (llega_a_1_iff x).trans (igual w (cero p b h))

theorem todo (p : viajero a) (b h : ℕ) :
    Collatz ↔ ∀ n, Nueva a b h n → n=0 := by
  constructor
  · intro c n l
    have e := (llega_a_1_iff _).mp (c (pico n) (by unfold pico;omega))
    exact unica l (cero p b h).1 (identicos_trans e (identicos_symm ocho))
  intro f x t
  obtain ⟨n,w⟩ := elige p b h t
  exact (destino p w).mpr (f n w.1)

theorem invariancia (p : viajero a) (r : viajero x) :
    Nueva a b h n ↔ Nueva x i j n := by
  unfold Nueva
  simp only [exacto p,exacto r]

end CodexBLaPrimeraUveDeCadaClase
#print axioms CodexBLaPrimeraUveDeCadaClase.unica
#print axioms CodexBLaPrimeraUveDeCadaClase.elige
#print axioms CodexBLaPrimeraUveDeCadaClase.igual
#print axioms CodexBLaPrimeraUveDeCadaClase.cero
#print axioms CodexBLaPrimeraUveDeCadaClase.destino
#print axioms CodexBLaPrimeraUveDeCadaClase.todo
#print axioms CodexBLaPrimeraUveDeCadaClase.invariancia
