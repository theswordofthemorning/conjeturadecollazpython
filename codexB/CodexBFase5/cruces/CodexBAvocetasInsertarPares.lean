import CodexBAvocetasGradoExactoDelCatalogo

/- Codex B · R756 · Avocetas. Antes de la fecha t hay u impares. Insertar seis por tres a la u pasos pares tiene un único efecto explícito en el índice de la V. -/
namespace CodexBAvocetasInsertarPares
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base)
open CodexBAvocetasPeriodoDeUnDestino (periodo potencia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def carga (u : ℕ) := (2^periodo u-1)/(9*3^u)
def ancho (t i : ℕ) := periodo (peso t (base i))
def inserta (t i : ℕ) := i+2^t*(iterar t (base i)*carga (peso t (base i)))

theorem reparto (u : ℕ) : 2^periodo u=1+9*3^u*carga u := by
  obtain ⟨b,e⟩ := potencia u
  rw [carga,e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)]

theorem alza (t i b : ℕ) :
    iterar t (base (i+2^t*b))=iterar t (base i)+3^peso t (base i)*(9*b) ∧
    peso t (base (i+2^t*b))=peso t (base i) := by
  rw [show base (i+2^t*b)=base i+2^t*(9*b) by unfold base;ring]
  exact alzar ..

theorem sube (t i : ℕ) :
    iterar t (base (inserta t i))=2^ancho t i*iterar t (base i) ∧
    peso t (base (inserta t i))=peso t (base i) := by
  rw [inserta,(alza ..).1,(alza ..).2,ancho,reparto]
  exact ⟨by ring,rfl⟩

theorem inicio {a t : ℕ} (l : a≤t) (i : ℕ) :
    peso a (base (inserta t i))=peso a (base i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [inserta,pow_add,mul_assoc]
  exact (alza ..).2

theorem paridades {a t : ℕ} (l : a<t) (i : ℕ) :
    iterar a (base (inserta t i))%2=iterar a (base i)%2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a+1≤t from l)
  rw [inserta,add_assoc,pow_add,mul_assoc,(alza ..).1,pow_add,pow_one,mul_assoc 2]
  rw [show ∀ x y : ℕ, x*(9*(2*y))=2*(x*(9*y)) by intros;ring]
  omega

end CodexBAvocetasInsertarPares
#print axioms CodexBAvocetasInsertarPares.reparto
#print axioms CodexBAvocetasInsertarPares.alza
#print axioms CodexBAvocetasInsertarPares.sube
#print axioms CodexBAvocetasInsertarPares.inicio
#print axioms CodexBAvocetasInsertarPares.paridades
