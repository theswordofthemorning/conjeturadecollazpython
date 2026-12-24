import CodexBAvocetasApareceUnTramoRecortable

/- Codex B · R760 · Avocetas. Una lista finita de cortes se lee de derecha a izquierda. Un corte fuera de rango deja los datos intactos. La operación conserva exactamente el destino y el peso. -/
namespace CodexBAvocetasLasOperacionesDelCatalogo
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base miembro primero)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasInsertarPares
open CodexBAvocetasReconstruirLaCola (conserva)
open CodexBAvocetasRecortarElIndice (corta reduce)
open CodexBAvocetasApareceUnTramoRecortable (Cabe positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def mete (t : ℕ) (d : ℕ × ℕ) :=
  if t≤d.1 then (d.1+ancho t d.2,inserta t d.2) else d

def aplica (a : List ℕ) (j i : ℕ) := a.foldr mete (j,i)
def vale (w y : ℕ) (d : ℕ × ℕ) := Trazo d.1 w (base d.2) y

variable {t j i : ℕ}

theorem una (w y t : ℕ) (d : ℕ × ℕ) : vale w y (mete t d) ↔ vale w y d := by
  unfold mete
  split
  next l => exact conserva l d.2 w y
  rfl

theorem todas (a : List ℕ) (j i w y : ℕ) : vale w y (aplica a j i) ↔ Trazo j w (base i) y := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    change vale w y (mete t (aplica a j i)) ↔ _
    rw [una,ih]

theorem inversa (a : Cabe j (base i) t (ancho t i)) :
    j-ancho t i<j ∧ mete t (j-ancho t i,reduce t i)=(j,i) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨e,r⟩ := corta h
  have u : 0<ancho t i := positivo _
  refine ⟨by omega,?_⟩
  simp only [mete,ite_eq_left (show t≤j-ancho t i by omega),e,r,
    Nat.sub_add_cancel (show ancho t i≤j by omega)]

end CodexBAvocetasLasOperacionesDelCatalogo
#print axioms CodexBAvocetasLasOperacionesDelCatalogo.una
#print axioms CodexBAvocetasLasOperacionesDelCatalogo.todas
#print axioms CodexBAvocetasLasOperacionesDelCatalogo.inversa
