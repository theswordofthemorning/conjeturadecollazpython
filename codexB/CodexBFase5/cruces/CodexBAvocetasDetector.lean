import CodexBAvocetasRepresentante

/- Codex B · R662 · Avocetas. En los relojes cuarto y tercero, la igualdad de dos ramas sólo es posible con origen uno. Se acota el aporte de los términos constantes. -/
namespace CodexBAvocetasDetector
open Salidas (T iterar)
open Reinicios (alzar peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Corto (k m x : ℕ) :=
  3*(2^k*iterar k x)≤3^peso k x*(3*x+m) ∧
    (0<peso k x → 3^peso k x*(3*x+1)≤3*(2^k*iterar k x))

variable {z v m k : ℕ}

theorem copia (l : Corto k m z) (t : ℕ) : Corto k m (z+2^k*t) := by
  unfold Corto at *
  rw [(alzar ..).1,(alzar ..).2]
  constructor
  · convert Nat.add_le_add_left l.1 (3*2^k*3^peso k z*t) using 1 <;> ring
  intro b
  convert Nat.add_le_add_left (l.2 b) (3*2^k*3^peso k z*t) using 1 <;> ring

theorem global (f : ∀ i<2^k, Corto k m i) (x : ℕ) : Corto k m x := by
  simpa only [Nat.mod_add_div] using copia (f (x%2^k) (Nat.mod_lt _ (by positivity))) (x/2^k)

theorem tres (x : ℕ) : Corto 3 4 x := by
  apply global
  unfold Corto
  decide +kernel

theorem cuatro (x : ℕ) : Corto 4 8 x := by
  apply global
  unfold Corto
  decide +kernel

theorem origen (a : 0<z) (b : 0<v)
    (g : iterar 4 (z+2*v)=iterar 3 (z+3*v)) : z=1 := by
  let x := z+2*v
  let y := z+3*v
  have hi := cuatro x
  have lo := tres y
  unfold Corto at hi lo
  have e : 2^4*iterar 4 x=2*(2^3*iterar 3 y) := by
    rw [show iterar 4 x=iterar 3 y from g]
    ring
  rcases le_or_gt (peso 4 x) (peso 3 y) with h|h
  · have f := BasesPadres.cota 3 y
    have s : 3*x+8<6*y := by unfold x y;omega
    have t := Nat.mul_lt_mul_of_pos_left s (by positivity : 0<3^peso 3 y)
    have j := Nat.mul_le_mul_right (3*x+8) (Nat.pow_le_pow_right (by decide : 0<3) h)
    have r : 3^peso 3 y*(6*y)≤3*(2^4*iterar 4 x) := by
      rw [e]
      convert Nat.mul_le_mul_left 6 f using 1 <;> ring
    exact False.elim ((j.trans_lt t).not_ge (r.trans hi.1))
  have f : 3^peso 3 y*3≤3^peso 4 x := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have r : 3^peso 3 y*(3*(3*x+1))≤3^peso 3 y*(2*(3*y+4)) := calc
    _ ≤ 3^peso 4 x*(3*x+1) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ f
    _ ≤ 3*(2^4*iterar 4 x) := hi.2 (by omega)
    _ ≤ _ := by rw [e];convert Nat.mul_le_mul_left 2 lo.1 using 1 <;> ring
  have s := Nat.le_of_mul_le_mul_left r (by positivity)
  unfold x y at s
  omega

end CodexBAvocetasDetector
#print axioms CodexBAvocetasDetector.copia
#print axioms CodexBAvocetasDetector.global
#print axioms CodexBAvocetasDetector.tres
#print axioms CodexBAvocetasDetector.cuatro
#print axioms CodexBAvocetasDetector.origen
