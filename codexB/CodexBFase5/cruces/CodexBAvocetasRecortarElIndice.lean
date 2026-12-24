import CodexBAvocetasReconstruirLaCola

/- Codex B · R758 · Avocetas. Si se ven los pares necesarios, la resta en el índice nunca sale del dominio. El origen recuperado vuelve a producir el índice grande. -/
namespace CodexBAvocetasRecortarElIndice
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base miembro primero)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasInsertarPares
open CodexBAvocetasUnaEntradaPorResto (resto)
open CodexBAvocetasReflejo (interior)
open CodexBUnImparNoBasta (pares)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {t b i : ℕ}

theorem suelo (t x : ℕ) : iterar t x<3^peso t x*(x/2^t+1) := by
  have l := Nat.mod_lt x (by positivity : 0<2^t)
  have h := interior (x:=x%2^t) (y:=2^t-x%2^t) (d:=t) (b:=1)
    (by rw [mul_one];omega) (by omega)
  rw [(resto t x).1,(resto t x).2,Nat.mul_succ]
  rw [mul_one] at h
  omega

theorem resta (h : 3^peso t (base i)*(9*b)≤ iterar t (base i)) : 2^t*b≤ i := by
  have a := Nat.lt_of_mul_lt_mul_left (h.trans_lt (suelo t (base i)))
  have e := Nat.mul_le_mul_left (2^t) (show 9*b≤base i/2^t by omega)
  have l := e.trans (Nat.mul_div_le (base i) (2^t))
  rw [mul_left_comm] at l
  unfold base at l
  omega

def reduce (t i : ℕ) :=
  i-2^t*(iterar (t+ancho t i) (base i)*carga (peso t (base i)))

theorem corta (h : peso (ancho t i) (iterar t (base i))=0) :
    ancho t (reduce t i)=ancho t i ∧ inserta t (reduce t i)=i := by
  let u := peso t (base i)
  let y := iterar (t+ancho t i) (base i)
  let b := y*carga u
  have e : iterar t (base i)=y+3^u*(9*b) := by
    have a := pares h
    rw [←Salidas.sumar] at a
    change iterar t (base i)=2^periodo u*y at a
    rw [a,reparto]
    unfold b
    ring
  have f : reduce t i+2^t*b=i := Nat.sub_add_cancel (resta (b:=b) (by rw [e];exact Nat.le_add_left ..))
  obtain ⟨r,l⟩ := alza t (reduce t i) b
  rw [f] at r l
  rw [e,←l] at r
  have z := Nat.add_right_cancel r
  refine ⟨by rw [ancho,ancho,←l],?_⟩
  rw [inserta,←l,←z]
  exact f

end CodexBAvocetasRecortarElIndice
#print axioms CodexBAvocetasRecortarElIndice.suelo
#print axioms CodexBAvocetasRecortarElIndice.resta
#print axioms CodexBAvocetasRecortarElIndice.corta
