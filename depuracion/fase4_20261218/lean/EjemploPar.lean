import PlazosPar

/- La primera entrada de una familia difícil para los plazos sí desciende.
   Conteo por paridades del atajo T, desde el paso cero. -/
namespace RelojPar
open Salidas Reinicios
set_option maxRecDepth 80000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1800

def v0 : ℕ := 385339504987413672654283372031388563147088381419645936104926703306900013097646476910664585760996319129204696581
def primero : ℕ := origen 65535 373 v0

def mantiene (b : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,x => decide (b ≤ x) && mantiene b k (T x)

theorem mantiene_todos {n b x : ℕ} (h : mantiene b n x=true) :
    ∀ j < n, b ≤ iterar j x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [mantiene,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j l
    cases j with
    | zero => exact h.1
    | succ j => exact ih h.2 j (by omega)

theorem concreto (q : ℕ) :
    let x := origen 65535 373 (v0+2^373*q)
    ∀ y < x, ∀ j ≤ 389, ∀ D ≤ j+592, iterar D y ≠ iterar j x := by
  have s : 2^373 ∣ iterar 16 (origen 65535 373 (v0+2^373*q)) + 1 := by
    rw [(salida (a:=65535) (B:=373) rfl).1]
    have k : 2^373 ∣ iterar 16 65535+3^(peso 16 65535+373)*v0+1 :=
      by decide +kernel
    rw [mul_add,←add_assoc,add_right_comm _ _ 1]
    exact Nat.dvd_add k (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  intro x y m j l D b e
  have := anticipado (by decide) (by decide +kernel) caso rfl s
    (by decide +kernel : 2^607 < 2^16*3^373) m l e
  omega

theorem tamano :
    v0 < 2^373 ∧ 2^974 ≤ primero ∧ primero < 2^975 ∧
    2^389 ∣ primero+1 ∧ ¬2^390 ∣ primero+1 := by decide +kernel

theorem descenso :
    (∀ j < 1257, primero ≤ iterar j primero) ∧
    iterar 1257 primero < primero ∧ peso 1257 primero = 793 :=
  ⟨mantiene_todos (by decide +kernel : mantiene primero 1257 primero=true),by decide +kernel⟩

theorem visita :
    (∀ j < 6015, 2 ≤ iterar j primero) ∧ iterar 6015 primero=1 ∧ peso 6015 primero=3180 :=
  ⟨mantiene_todos (by decide +kernel : mantiene 2 6015 primero=true),by decide +kernel⟩

#print axioms concreto
#print axioms tamano
#print axioms descenso
#print axioms visita
end RelojPar
