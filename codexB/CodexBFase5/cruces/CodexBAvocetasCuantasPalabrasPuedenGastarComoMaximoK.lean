import CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto

/- Codex B · R1667 · Avocetas. Para P pausas de la guía el número de palabras con gasto hasta K se acota por una suma de productos de dos binomiales. -/
namespace CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (anterior cargo balance contiene coste_min tope)
open CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo (citas codigo crece estricta rango_inyectivo dentro cantidad lee)
open CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto (huella recupera reconstruye)

def opciones (P K : ℕ) := ∑s ∈ range (K/2+1),P.choose s*(K-s).choose s
def pares (d x K : ℕ) := (range (K/2+1)).biUnion fun s=>
  powersetCard s (quietas d x) ×ˢ powersetCard s (range (K-s))

theorem permite (h : Admite d x y) (t : total d x y≤K) :
    huella d x y ∈ pares d x K := by
  obtain ⟨a,g⟩ := tope h t
  apply mem_biUnion.mpr
  refine ⟨(abren d x y).card,mem_range.mpr (by omega),mem_product.mpr ⟨?_,?_⟩⟩
  · apply mem_powersetCard.mpr
    refine ⟨?_,rfl⟩
    intro i u
    obtain ⟨l,f,_⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨l,f⟩
  apply mem_powersetCard.mpr
  refine ⟨?_,cantidad h⟩
  intro i u
  apply mem_range.mpr
  change i ∈ codigo d x y at u
  rcases mem_union.mp u with v|v
  · have := dentro v
    omega
  exact (mem_Ico.mp v).2.trans_le g

theorem cota (p : (quietas d x).card≤P) (K : ℕ) :
    (pares d x K).card≤opciones P K := by
  refine card_biUnion_le.trans (sum_le_sum fun i _=>?_)
  rw [card_product,card_powersetCard,card_powersetCard,card_range]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ p)

theorem cuenta {s : Finset ℕ} (p : (quietas d x).card≤P)
    (h : ∀y ∈ s, y<2^d ∧ Admite d x y ∧ total d x y≤K) :
    s.card≤opciones P K := by
  refine le_trans (card_le_card_of_injOn (huella d x) ?_ ?_) (cota p K)
  · intro i t
    exact permite (h i t).2.1 (h i t).2.2
  intro i u j v e
  obtain ⟨a,b,_⟩ := h i u
  obtain ⟨c,f,_⟩ := h j v
  exact (reconstruye b f e).eq_of_lt_of_lt a c

end CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK
#print axioms CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK.permite
#print axioms CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK.cota
#print axioms CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK.cuenta
