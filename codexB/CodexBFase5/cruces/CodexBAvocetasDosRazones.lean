import CodexBAvocetasFalsosPositivos

/- Codex B · R675 · Avocetas. En una ventana de cuatro pasos, con el origen entre cero y el paso, sólo caben dos razones de pendientes. -/
namespace CodexBAvocetasDosRazones
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasDetector (Corto global)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def factor (i a : ℕ) := 2^(4-i)*3^a

variable {i j z v x : ℕ}

theorem corto (l : i≤4) (x : ℕ) : Corto i 8 x := by
  apply global
  interval_cases i <;> unfold Corto <;> decide +kernel

theorem dos (x : ℕ) : Corto 2 2 x := by
  apply global
  unfold Corto
  decide +kernel

theorem pocos (i x : ℕ) : peso i x≤ i := by
  induction i generalizing x with
  | zero => simp [peso]
  | succ i ih =>
    rw [peso]
    have := ih (Salidas.T x)
    omega

theorem cota (l : i≤4) (x : ℕ) :
    factor i (peso i x)*(3*x)≤48*iterar i x ∧
    48*iterar i x≤factor i (peso i x)*(3*x+8) := by
  have b : 2^(4-i)*2^i=16 := by rw [←pow_add,Nat.sub_add_cancel l];rfl
  have t : 48*iterar i x=2^(4-i)*(3*(2^i*iterar i x)) := by
    have h := congrArg (fun m=>3*m*iterar i x) b
    convert h.symm using 1; ring
  rw [t,factor,mul_assoc,mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ (by convert Nat.mul_le_mul_left 3 (BasesPadres.cota i x) using 1; ring),
    Nat.mul_le_mul_left _ (corto l x).1⟩

theorem razones (l : i≤4) (r : j≤4) (a : 0<z) (h : z<v) (b : 9≤v)
    (g : iterar i (z+2*v)=iterar j (z+3*v)) :
    6*factor j (peso j (z+3*v))<5*factor i (peso i (z+2*v)) ∧
    16*factor i (peso i (z+2*v))<27*factor j (peso j (z+3*v)) := by
  let x := z+2*v
  let y := z+3*v
  let A := factor i (peso i x)
  let B := factor j (peso j y)
  have q : 0<B := by unfold B factor;positivity
  have f : iterar i x=iterar j y := g
  have u : A*(3*x) ≤ B*(3*y+8) := by
    have t := (cota l x).1
    rw [f] at t
    exact t.trans (cota r y).2
  have w : B*(3*y) ≤ A*(3*x+8) := by
    have t := (cota r y).1
    rw [←f] at t
    exact t.trans (cota l x).2
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=3*x+8)
    calc
      6*B*(3*x+8) = B*(6*(3*x+8)) := by ring
      _ < B*(5*(3*y)) := Nat.mul_lt_mul_of_pos_left (by unfold x y;omega) q
      _ ≤ 5*A*(3*x+8) := by convert Nat.mul_le_mul_left 5 w using 1 <;> ring
  apply Nat.lt_of_mul_lt_mul_right (a:=3*x)
  calc
    16*A*(3*x) ≤ B*(16*(3*y+8)) := by convert Nat.mul_le_mul_left 16 u using 1 <;> ring
    _ < B*(27*(3*x)) := Nat.mul_lt_mul_of_pos_left (by unfold x y;omega) q
    _ = 27*B*(3*x) := by ring

end CodexBAvocetasDosRazones
#print axioms CodexBAvocetasDosRazones.corto
#print axioms CodexBAvocetasDosRazones.dos
#print axioms CodexBAvocetasDosRazones.pocos
#print axioms CodexBAvocetasDosRazones.cota
#print axioms CodexBAvocetasDosRazones.razones
