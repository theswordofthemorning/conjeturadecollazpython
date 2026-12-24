import CodexBAvocetasUnaFugaTocariaCadaIntervalo

/- Codex B · R1425 · Avocetas. Una columna que sigue ganando en la base y perdiendo en sus copias positivas tiene una caracterización exacta. -/
namespace CodexBAvocetasLaExcepcionQueNoSeVa
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas precede no_baja)
open CodexBAvocetasElUmbralDeLasCopiasAltas (estable)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente)
open CodexBAvocetasUnaRepeticionDescartaLaRama (inyectiva)
open CodexBAvocetasRamasDeCerosYOrbitasInyectivas (fuga dual)
open CodexBAvocetasUnaFugaDariaInfinitasRamas (sin_tope techo)
open CodexBAvocetasLaFilaDeUnRecord (visita pareja transfiere)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida (levanta doble pierde)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo origen altas uniforme)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (caracteriza minimo visita_min acota gana propio fuerza)
open CodexBAvocetasCuandoUnaLlegadaSeAdelanta (un_paso temprano repite dos)
open CodexBAvocetasUnOrigenPermanentePorCuencaCiclica (otra vuelve cuenca unico caracter)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente llega fondo paga tras exacto fijo)
open CodexBAvocetasUnaFugaTocariaCadaIntervalo (intervalo barrera)

def Excepcion (n : ℕ) := ∃D, ∀d≥D,
  Vence d n ∧ ∀b>0, ¬Vence d (n+2^d*b)

theorem persiste (n : ℕ) : Excepcion n ↔ Fondo n ∧ ¬Permanente n := by
  constructor
  · rintro ⟨D,h⟩
    exact ⟨fun d=>precede (h (D+d) (by omega)).1 (by omega),
      fun t=>(h D le_rfl).2 1 (by decide) (levanta t D (by decide))⟩
  rintro ⟨a,t⟩
  obtain ⟨D,b⟩ := altas n
  exact ⟨D,fun d l=>⟨a d,fun x p u=>t ((b d l x p).mp u)⟩⟩

theorem copia (n : ℕ) : Excepcion n ↔
    ∀D, ∃d≥D, Vence d n ∧ ¬Vence d (n+2^d) := by
  constructor
  · rintro ⟨j,h⟩ D
    obtain ⟨v,b⟩ := h (max D j) (le_max_right ..)
    exact ⟨_,le_max_left ..,v,by simpa using b 1 (by decide)⟩
  intro t
  apply (persiste _).mpr
  constructor
  · intro j
    obtain ⟨d,a,v,_⟩ := t j
    exact precede v a
  intro a
  obtain ⟨d,_,_,b⟩ := t 0
  exact b (by simpa using levanta a d (by decide : 0<1))

theorem ciclica (p : 0<n) (t : ¬Libre n) : Excepcion n ↔ Fondo n := by
  rw [persiste]
  exact ⟨And.left,fun a=>⟨a,fun b=>t (inyectiva p b)⟩⟩

end CodexBAvocetasLaExcepcionQueNoSeVa
#print axioms CodexBAvocetasLaExcepcionQueNoSeVa.persiste
#print axioms CodexBAvocetasLaExcepcionQueNoSeVa.copia
#print axioms CodexBAvocetasLaExcepcionQueNoSeVa.ciclica
