import CodexBAvocetasCobertura
import CodexBPesoDeUnaOrbitaAcotada

/- Codex B · R654 · Avocetas. En cualquier órbita positiva acotada, cada bloque de longitud calculable reduce al menos a la mitad la pendiente de la rama. -/
namespace CodexBAvocetasContraccion
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBPesoDeUnaOrbitaAcotada (Acotada domina)
open CodexBAvocetasDemora (baja)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def bloque (M : ℕ) := 12*M*M+1
def bits (n : ℕ) := Nat.log 2 n + 1
def radio (M P e : ℕ) := bloque M*(e+bits ((M+P)*M))

variable {x M P e k : ℕ}

theorem tope (n : ℕ) : n<2^bits n := Nat.lt_pow_succ_log_self (by decide) _

theorem positivo (p : 0<x) (i : ℕ) : 0 < iterar i x := by
  have b := p.trans_le (baja i x)
  exact Nat.pos_of_mul_pos_left b

theorem mueve (u : Acotada x M) (n : ℕ) : Acotada (iterar n x) M := by
  intro i
  rw [←sumar]
  exact u _

theorem reduce (p : 0<x) (u : Acotada x M) (t : ℕ) :
    2^t*3^peso (bloque M*t) x ≤ 2^(bloque M*t) := by
  induction t with
  | zero => simp [peso]
  | succ t ih =>
    have f := domina (positivo p (bloque M*t)) (mueve u _) (i:=bloque M)
      (by unfold bloque;omega)
    rw [Nat.mul_succ,Cota.sumaPeso,pow_succ 2 t,pow_add (3:ℕ),pow_add]
    exact (show 2^t*2*(3^peso (bloque M*t) x*3^peso (bloque M) (iterar (bloque M*t) x)) =
      2^t*3^peso (bloque M*t) x*(2*3^peso (bloque M) (iterar (bloque M*t) x)) by ring).le.trans
        (Nat.mul_le_mul ih f)

theorem resto (p : 0<x) (u : Acotada x M) (k : ℕ) : 3^peso k x≤2^k*M :=
  (Nat.le_mul_of_pos_right _ p).trans
    ((BasesPadres.cota k x).trans (Nat.mul_le_mul_left _ (u k)))

theorem cadena (p : 0<x) (u : Acotada x M) {t : ℕ} (l : bloque M*t≤k) :
    2^t*3^peso k x≤2^k*M := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Cota.sumaPeso,pow_add,pow_add,←mul_assoc,mul_assoc (2^(bloque M*t))]
  exact Nat.mul_le_mul (reduce p u t) (resto (positivo p _) (mueve u _) j)

theorem distancia (p : 0<x) (u : Acotada x M)
    (b : 2^k ≤ 2^e*(M+P)*3^peso k x) : k<radio M P e := by
  by_contra! h
  have t := cadena p u h
  have z : 2^(e+bits ((M+P)*M)) ≤ 2^e*((M+P)*M) := by
    apply Nat.le_of_mul_le_mul_right (c:=3^peso k x) _ (by positivity)
    exact t.trans ((Nat.mul_le_mul_right M b).trans (le_of_eq (by ring)))
  rw [pow_add] at z
  exact (tope _).not_ge (Nat.le_of_mul_le_mul_left z (by positivity))

end CodexBAvocetasContraccion
#print axioms CodexBAvocetasContraccion.tope
#print axioms CodexBAvocetasContraccion.positivo
#print axioms CodexBAvocetasContraccion.mueve
#print axioms CodexBAvocetasContraccion.reduce
#print axioms CodexBAvocetasContraccion.resto
#print axioms CodexBAvocetasContraccion.cadena
#print axioms CodexBAvocetasContraccion.distancia
