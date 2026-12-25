import CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres

/- Codex B · R2093 · Avocetas. Una visita desde el uno trasladado a una columna con incremento suficiente se refleja en una visita desde el uno original. -/
namespace CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (identidad)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace)

variable {z k A C : ℕ}

theorem nulo (j : ℕ) : iterar j 0=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change iterar j 0=0
    exact ih

theorem regreso (p : 0<z) (u : z*C≤A) (v : 3^k ∣ A)
    (e : iterar k (1+C)=z+A) : iterar k 1=z := by
  obtain ⟨b,f⟩ := dvd_trans (pow_dvd_pow 3 (pocos k (1+C))) v
  rw [f] at e u
  obtain ⟨x,l,t,w⟩ := deshace e
  have r : 1≤x := by
    by_contra! g
    rw [show x=0 by omega,nulo] at l
    omega
  have a : 3^peso k (1+C)≤2^k*z := by
    rw [w,← l,identidad]
    exact (Nat.le_mul_of_pos_right _ r).trans (Nat.le_add_right ..)
  have h : 3^peso k (1+C)*C≤3^peso k (1+C)*(2^k*b) := by
    calc
      _ ≤ 2^k*z*C := Nat.mul_le_mul_right C a
      _ = 2^k*(z*C) := Nat.mul_assoc ..
      _ ≤ 2^k*(3^peso k (1+C)*b) := Nat.mul_le_mul_left _ u
      _ = _ := Nat.mul_left_comm ..
  have m : C≤2^k*b := Nat.le_of_mul_le_mul_left h (by positivity)
  exact (show x=1 by omega) ▸ l

theorem anterior (e : T z=1) : z=2 := by
  unfold T at e
  split at e <;> omega

theorem ciclo (k : ℕ) : iterar k 1=1 ∨ iterar k 1=2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Salidas.sumar]
    rcases ih with h|h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl rfl

end CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace
#print axioms CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace.nulo
#print axioms CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace.regreso
#print axioms CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace.anterior
#print axioms CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace.ciclo
