import CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo

/- Codex B · R1666 · Avocetas. Las aperturas y los rangos de los cierres con los sitios de saldo distinguen todas las palabras admitidas en un período binario. -/
namespace CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (anterior cargo balance contiene coste_min tope)
open CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo (citas codigo crece estricta rango_inyectivo dentro cantidad lee)

def huella (d x y : ℕ) := (abren d x y,codigo d x y)

theorem recupera (u : Admite d x y) (v : Admite d x z) (t : i<d)
    (h : peso i y=peso i z) (r : rango i x y=rango i x z)
    (e : huella d x y=huella d x z) : avanza i y ↔ avanza i z := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  by_cases g : avanza i x
  · rcases lt_or_eq_of_le (u i t.le) with w|w
    · have l := lee t ⟨g,w⟩
      rw [b,r,lee t ⟨g,show peso i x<peso i z by omega⟩] at l
      exact not_iff_not.mp l.symm
    have s := u (i+1) t
    have q := v (i+1) t
    rw [paso i x,paso i y,ite_eq_left g] at s
    rw [paso i x,paso i z,ite_eq_left g] at q
    split_ifs at s q <;> first | tauto | omega
  have l : i ∈ abren d x y ↔ i ∈ abren d x z := by rw [a]
  simpa [abren,t,g] using l

theorem lecturas (u : Admite d x y) (v : Admite d x z)
    (e : huella d x y=huella d x z) (t : i≤d) :
    peso i y=peso i z ∧ rango i x y=rango i x z := by
  induction i with
  | zero => simp [peso,rango,activas]
  | succ i ih =>
    obtain ⟨h,r⟩ := ih (by omega)
    have a := recupera u v t h r e
    constructor
    · rw [paso i y,paso i z,h]
      simp only [a]
    rw [activacion,activacion,h,r]

theorem reconstruye (u : Admite d x y) (v : Admite d x z)
    (e : huella d x y=huella d x z) : y≡z [MOD 2^d] :=
  mismo_resto fun _ t=>(lecturas u v e t).1

end CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto
#print axioms CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto.recupera
#print axioms CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto.lecturas
#print axioms CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto.reconstruye
