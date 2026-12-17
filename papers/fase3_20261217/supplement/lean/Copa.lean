/-
  Atajo T de Salidas. Para compilar, generar Salidas.olean y PuenteFases.olean
  como se indica en LECTURA_INTERNA.md. Sin Mathlib.
-/
import PuenteFases

namespace Copa
open Salidas PuenteFases

def P (t : Nat) := 27*t + 20
def Llega (n : Nat) := ∃ i, iterar i n = 1
def Junta (x y : Nat) := ∃ i j, iterar i x = iterar j y

theorem avanza (n i : Nat) : Llega (iterar i n) ↔ Llega n := by
  constructor
  · rintro ⟨j, h⟩
    exact ⟨i+j, by rw [sumar, h]⟩
  · rintro ⟨j, h⟩
    have h1 : ∀ k, iterar k 1 = 1 ∨ iterar k 1 = 2 := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [sumar k 1]
        rcases ih with a | a <;> rw [a] <;> decide
    have hh : Llega (iterar j (iterar i n)) := by
      rw [← sumar, Nat.add_comm, sumar, h]
      rcases h1 i with a | a <;> rw [a]
      · exact ⟨0, rfl⟩
      · exact ⟨1, by decide⟩
    obtain ⟨k, hk⟩ := hh
    exact ⟨j+k, by rw [sumar, hk]⟩

theorem mismo_fin {x y : Nat} (h : Junta x y) : Llega x ↔ Llega y := by
  obtain ⟨i,j,e⟩ := h
  rw [← avanza x i, ← avanza y j, e]

theorem un_paso (n : Nat) : Llega (T n) ↔ Llega n := avanza n 1

theorem dobles (i x : Nat) : iterar i (2^i*x) = x := by
  induction i with
  | zero => simp [iterar]
  | succ i ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, iterar, paso (2^i*x) (by omega), ih]

theorem toda_unidad (x : Nat) (h : x % 3 ≠ 0) :
    ∃ t, Junta (P t) x := by
  have tabla : ∀ r : Fin 27, r.val % 3 ≠ 0 →
      ((List.range 18).any fun i => (2^i*r.val) % 27 == 20) = true := by
    decide +kernel
  have hx := tabla ⟨x % 27, by omega⟩ (by simp; omega)
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hx
  change (2^i*(x%27))%27 == 20 at hi
  have ht : (2^i*x) % 27 = 20 := by
    rw [Nat.mul_mod_mod] at hi
    exact eq_of_beq hi
  refine ⟨(2^i*x)/27, i, 0, ?_⟩
  rw [show P ((2^i*x)/27) = 2^i*x by unfold P; omega, dobles, iterar]

theorem universal (h : ∀ t, Llega (P t)) (n : Nat) (hn : n > 0) : Llega n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | ho
    · rw [← un_paso n, paso (n/2) (by omega)]
      exact ih (n/2) (by omega) (by omega)
    · have hu : T n % 3 ≠ 0 := by unfold T; split <;> omega
      obtain ⟨t, ht⟩ := toda_unidad (T n) hu
      exact (un_paso n).mp ((mismo_fin ht).mp (h t))

/-- Dos familias de parejas con relojes independientes, sin exigir pesos. -/
def Enlaces : Prop :=
  (∀ u, 1 ≤ u → Junta (27*u+10) (27*u+20)) ∧
  (∀ u, Junta (54*u+47) (54*u+40))

theorem criterio : (∀ n, 0 < n → Llega n) ↔ Enlaces := by
  constructor
  · intro h
    have par : ∀ x y, 0 < x → 0 < y → Junta x y := by
      intro x y hx hy
      obtain ⟨i,hi⟩ := h x hx
      obtain ⟨j,hj⟩ := h y hy
      exact ⟨i,j,hi.trans hj.symm⟩
    exact ⟨fun _ _ => par _ _ (by omega) (by omega),
           fun _ => par _ _ (by omega) (by omega)⟩
  · rintro ⟨he,ho⟩
    apply universal
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t = 0
      · exact ⟨6, by rw [ht]; decide⟩
      have hb := ih (t/2) (by omega)
      unfold P at hb ⊢
      by_cases hpar : t % 2 = 0
      · rw [← un_paso, paso (27*(t/2)+10) (by omega)]
        exact (mismo_fin (he (t/2) (by omega))).mpr hb
      · rw [show 27*t+20 = 54*(t/2)+47 by omega]
        apply (mismo_fin (ho (t/2))).mpr
        rw [← un_paso, paso (27*(t/2)+20) (by omega)]
        exact hb

theorem fase5 (n q : Nat) (hn : n+5 = 2^16*q) :
    iterar 16 n + 7 = 3^11*q ∧ iterar 16 n % 27 = 20 := by
  have hx := traslado 16 n 5 q (by decide) hn
  rw [show referencia 16 5 = 7 by decide, show peso 16 5 = 11 by decide] at hx
  exact ⟨hx, by omega⟩

theorem desde_trece (x : Nat) (h : x % 27 = 13) : T x % 27 = 20 := by
  unfold T
  split <;> omega

theorem fase17 (n q : Nat) (hn : n+17 = 2^16*q) :
    iterar 16 n + 41 = 3^11*q ∧ iterar 17 n % 27 = 20 := by
  have hx := traslado 16 n 17 q (by decide) hn
  rw [show referencia 16 17 = 41 by decide, show peso 16 17 = 11 by decide] at hx
  refine ⟨hx, ?_⟩
  rw [show 17 = 16+1 by decide, sumar, abrir 0, iterar]
  exact desde_trece (iterar 16 n) (by omega)

theorem fase1 (n a q : Nat) (ha : a ≥ 3) (hq : q % 2 = 1) (hn : n+1 = 2^a*q) :
    iterar (a+2) n % 27 = 20 := by
  have hx := repetir vuelta1 a n q hn
  rw [Nat.one_mul] at hx
  have h3 : 3^a % 2 = 1 := by rw [Nat.pow_mod]; simp
  have he : (3^a*q)%2 = 1 := by rw [Nat.mul_mod, h3, hq]
  have h27 : 27 ∣ 3^a*q := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 ha) _
  rw [sumar, show 2 = 1+1 by decide, sumar]
  apply desde_trece
  rw [abrir, iterar, paso (iterar a n/2) (by omega)]
  omega

end Copa

#print axioms Copa.criterio
#print axioms Copa.fase1
#print axioms Copa.fase5
#print axioms Copa.fase17
