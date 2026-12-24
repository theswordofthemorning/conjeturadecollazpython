import CodexBAvocetasVentanaDeCuatro

/- Codex B · R678 · Avocetas. Al mirar desde el otro borde aparece el mapa con signo menos. Las dos distancias conservan la misma paridad durante d pasos. -/
namespace CodexBAvocetasReflejo
open Salidas (T iterar)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def menos (x : ℕ) := if x%2=0 then x/2 else (3*x-1)/2
def retro : ℕ → ℕ → ℕ
  | 0,x => x
  | d+1,x => retro d (menos x)

variable {x y b d : ℕ}

theorem vivo (u : 0<y) (d : ℕ) : 0<retro d y := by
  induction d generalizing y with
  | zero => exact u
  | succ d ih =>
    rw [retro]
    apply ih
    unfold menos
    split <;> omega

theorem fijo (d : ℕ) : retro d 1=1 := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem paso (e : x+y=2*b) : x%2=y%2 ∧ T x+menos y=3^(x%2)*b := by
  have t : x%2=y%2 := by omega
  refine ⟨t,?_⟩
  unfold T menos
  rw [←t]
  split
  next u => rw [u,pow_zero];omega
  next u => rw [show x%2=1 by omega,pow_one];omega

theorem simultanea (e : x+y=2^d*b) :
    iterar d x+retro d y=3^peso d x*b := by
  induction d generalizing x y b with
  | zero => simpa only [iterar,retro,peso,pow_zero] using e
  | succ d ih =>
    rw [pow_succ',mul_assoc] at e
    have t := (paso e).2
    rw [mul_left_comm] at t
    rw [iterar,retro,peso,ih t,pow_add]
    ring

theorem interior (e : x+y=2^d*b) (u : 0<y) :
    iterar d x<3^peso d x*b := by
  have t := simultanea e
  have f := vivo u d
  omega

theorem uno (e : x+y=2^d*b) :
    iterar d x+1=3^peso d x*b ↔ retro d y=1 := by
  rw [←simultanea e]
  omega

end CodexBAvocetasReflejo
#print axioms CodexBAvocetasReflejo.vivo
#print axioms CodexBAvocetasReflejo.fijo
#print axioms CodexBAvocetasReflejo.paso
#print axioms CodexBAvocetasReflejo.simultanea
#print axioms CodexBAvocetasReflejo.interior
#print axioms CodexBAvocetasReflejo.uno
