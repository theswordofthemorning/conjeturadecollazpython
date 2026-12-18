import Bloques
/-!
Cómo usar la condición en un verificador. Se acepta una reunión de ambos
extremos, o excluir ambos de la marca del padre. Los testigos de exclusión
son suficientes y no se presupone que existan.
-/
namespace Auditoria
open CollatzPosDens.Level.FixedTime

theorem vuelta (x : ℕ) : SeUnen collatz x 1 ↔ ∃ i : ℕ, collatz^[i] x = 1 := by
  constructor
  · rintro ⟨i,j,e⟩
    have r : collatz^[3] 1 = 1 := by decide
    have aux : ∀ n : ℕ, collatz^[3*n] 1 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ,Function.iterate_add_apply,r,ih]
    refine ⟨2*j+i,?_⟩
    rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,
      show 2*j+j=3*j by omega,aux]
  · rintro ⟨i,e⟩
    exact ⟨i,0,e⟩

def Fuera (u r y : ℕ) : Prop :=
  ∃ z, 0 < z ∧ SeUnen collatz y z ∧
      ∀ t, Progresion u r t ≤ z → Menor (Progresion u r t)

theorem fuera_excluye {u r y : ℕ} (h : Fuera u r y) : ¬ Marca u r y := by
  obtain ⟨z,hz,e,base⟩ := h
  rintro ⟨t,hn,ey⟩
  apply hn
  rcases le_or_gt (Progresion u r t) z with ht|ht
  · exact base t ht
  · exact ⟨z,hz,ht,ey.simetria.transita e⟩

theorem fuera_por_altura {u r y z : ℕ} (h : SeUnen collatz y z)
    (hz : 0 < z) (hr : z < r) : Fuera u r y := by
  refine ⟨z,hz,h,?_⟩
  intro t ht
  unfold Progresion at ht
  omega

theorem cubre {u r q : ℕ}
    (h : SeUnen tmap (4*q-2) (4*q-1) ∨
      (Fuera u r (4*q-2) ∧ Fuera u r (4*q-1))) :
    ¬ borde (Marca u r) q := by
  rintro ⟨_,hb⟩
  apply hb
  rcases h with h|⟨l,d⟩
  · have e := mismos_relojes.mp h
    exact ⟨marca_estable _ _ _ _ e,marca_estable _ _ _ _ e.simetria⟩
  · exact iff_of_false (fuera_excluye l) (fuera_excluye d)

theorem usar_en_212383 {B : ℕ → Prop}
    (acepta : ∀ q, q%24=19 → ¬ B q →
      SeUnen tmap (4*q-2) (4*q-1) ∨
      (Fuera 589824 212383 (4*q-2) ∧ Fuera 589824 212383 (4*q-1)))
    (serie : Summable (tasa (quedan B))) :
    ∀ t : ℕ, ∃ y, 0 < y ∧ y < 212383 + 589824*t ∧
      SeUnen tmap (212383+589824*t) y := by
  have hr : Retira 589824 212383 := by
    apply por_bloques_212383 _ serie
    intro q h
    by_contra hn
    exact cubre (acepta q h.1 hn) h
  intro t
  rw [Nat.add_comm]
  obtain ⟨y,hy,ht,e⟩ := hr t
  exact ⟨y,hy,ht,mismos_relojes.mpr e⟩

theorem usar_global {B : ℕ → Prop}
    (acepta : ∀ q, q%24=19 → ¬ B q → SeUnen tmap (4*q-2) (4*q-1))
    (serie : Summable (tasa (quedan B))) :
    ∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1 := by
  intro x hx
  apply (vuelta x).mp
  refine global ?_ (por_serie serie) x hx
  intro q h
  by_contra hn
  exact h.2 (mismos_relojes.mp (acepta q h.1 hn))

#print axioms vuelta
#print axioms cubre
#print axioms usar_en_212383
#print axioms usar_global
end Auditoria
