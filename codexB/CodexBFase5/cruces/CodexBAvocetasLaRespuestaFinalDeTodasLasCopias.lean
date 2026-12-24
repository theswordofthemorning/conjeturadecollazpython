import CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida

/- Codex B · R1419 · Avocetas. Para cada columna fija las copias positivas estabilizan simultáneamente la respuesta a los plazos crecientes. -/
namespace CodexBAvocetasLaRespuestaFinalDeTodasLasCopias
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

def Fondo (n : ℕ) := ∀d,Vence d n

theorem origen (n : ℕ) : ∃D, ∀d≥D, (Vence d n ↔ Fondo n) := by
  by_cases h : Fondo n
  · exact ⟨0,fun d _=>⟨fun _=>h,fun a=>a d⟩⟩
  obtain ⟨j,a⟩ := not_forall.mp h
  exact ⟨j,fun d l=>⟨fun v=>False.elim (a (precede v l)),fun v=>v d⟩⟩

theorem altas (n : ℕ) : ∃D, ∀d≥D, ∀b>0, (Vence d (n+2^d*b) ↔ Permanente n) := by
  by_cases h : Permanente n
  · exact ⟨0,fun d _ _ p=>⟨fun _=>h,fun v=>levanta v d p⟩⟩
  obtain ⟨j,a⟩ := not_forall.mp h
  exact ⟨j+j,fun d l _ p=>⟨fun v=>False.elim (pierde a l p v),fun v=>levanta v d p⟩⟩

theorem uniforme (M : ℕ) : ∃D, ∀d≥D, ∀n≤M,
    (Vence d n ↔ Fondo n) ∧ (∀b>0, Vence d (n+2^d*b) ↔ Permanente n) := by
  have individual (n : ℕ) : ∃D, ∀d≥D,
      (Vence d n ↔ Fondo n) ∧ (∀b>0, Vence d (n+2^d*b) ↔ Permanente n) := by
    obtain ⟨j,t⟩ := origen n
    obtain ⟨k,a⟩ := altas n
    exact ⟨max j k,fun d l=>⟨t d (by omega),a d (by omega)⟩⟩
  induction M with
  | zero =>
    obtain ⟨D,t⟩ := individual 0
    exact ⟨D,fun d l n a=>by rw [show n=0 by omega];exact t d l⟩
  | succ M ih =>
    obtain ⟨D,t⟩ := ih
    obtain ⟨K,a⟩ := individual (M+1)
    refine ⟨max D K,fun d l n p=>?_⟩
    rcases eq_or_lt_of_le p with r|r
    · subst n;exact a d (by omega)
    exact t d (by omega) _ (by omega)

end CodexBAvocetasLaRespuestaFinalDeTodasLasCopias
#print axioms CodexBAvocetasLaRespuestaFinalDeTodasLasCopias.origen
#print axioms CodexBAvocetasLaRespuestaFinalDeTodasLasCopias.altas
#print axioms CodexBAvocetasLaRespuestaFinalDeTodasLasCopias.uniforme
