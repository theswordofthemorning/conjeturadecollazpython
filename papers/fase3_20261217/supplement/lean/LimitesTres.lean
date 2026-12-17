/- Límites de los dos relojes para la base de tres unos. -/
import TresUnos
namespace TresUnos
open Salidas

/-- Retroceder por numeradores de denominador 23. La guarda 23 ≤ 2*y
    hace fallar el certificado cuando habría que usar negativos. -/
def excluye : Nat → Nat → Bool
  | 0, y => decide (y % 8 ≠ 1)
  | d+1, y => decide (y % 8 ≠ 1) && excluye d (2*y) &&
       (decide (y % 3 ≠ 1) || (decide (23 ≤ 2*y) && excluye d ((2*y-23)/3)))

theorem correcto23 (d y : Nat) (h : excluye d y = true)
    (j m : Nat) (hj : j ≤ d) (hm : m%8 = 7) (l k : Nat)
    (e : 23*iterar j m + 8*3^d*l = y + 8*3^d*k) : False := by
  induction d generalizing j y l k with
  | zero =>
    simp [excluye] at h
    rw [show j = 0 by omega, iterar] at e
    omega
  | succ d ih =>
    simp only [excluye, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [Nat.mul_assoc 8, Nat.mul_assoc 8] at e
    cases j with
    | zero =>
      rw [iterar] at e
      omega
    | succ j =>
      rw [sumar j 1, iterar, iterar] at e
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at e
      unfold T at e
      split at e
      · apply ih _ h.1.2 j (by omega) (6*l) (6*k)
        rw [Nat.mul_assoc 8, Nat.mul_assoc 8, Nat.mul_left_comm (3^d) 6,
            Nat.mul_left_comm (3^d) 6]
        omega
      · have g : 23 ≤ 2*y ∧ excluye d ((2*y-23)/3) = true := by
          rcases h.2 with a | a
          · omega
          · exact a
        apply ih _ g.2 j (by omega) (2*l) (2*k)
        rw [Nat.mul_assoc 8, Nat.mul_assoc 8, Nat.mul_left_comm (3^d) 2,
            Nat.mul_left_comm (3^d) 2]
        omega

def Ciclo (r : Nat) := r = 5 ∨ r = 19 ∨ r = 40 ∨ r = 20 ∨ r = 10

theorem inicio23 (r x k : Nat) (hr : Ciclo r) (hx : 23*x = r + 8*3^10*k)
    (j m : Nat) (hj : j ≤ 10) (hm : m%8 = 7) (he : x = iterar j m) : False := by
  have ht : excluye 10 (r+8*3^10) = true := by
    rcases hr with h|h|h|h|h <;> rw [h] <;> decide +kernel
  exact correcto23 _ _ ht j m hj hm 1 k (by omega)

theorem ventana23 (h x r k : Nat) (hr : Ciclo r)
    (hx : 23*x = r + 8*3^10*2^h*k)
    (i j m : Nat) (hi : i ≤ h) (hj : j ≤ 10) (hm : m%8 = 7)
    (he : iterar i x = iterar j m) : False := by
  induction h generalizing i x r k with
  | zero =>
    rw [show i = 0 by omega, iterar] at he
    exact inicio23 r x k hr hx j m hj hm he
  | succ h ih =>
    rw [show 2^(h+1) = 2*2^h by exact Nat.pow_succ', Nat.mul_assoc (8*3^10), Nat.mul_assoc 2] at hx
    cases i with
    | zero =>
      rw [iterar] at he
      exact inicio23 r x (2*(2^h*k)) hr hx j m hj hm he
    | succ i =>
      rw [iterar] at he
      by_cases hp : x % 2 = 0
      · apply ih (T x) (r/2) k _ _ i (by omega) he
        · unfold Ciclo at *
          omega
        · rw [Nat.mul_assoc (8*3^10)]
          unfold T
          split <;> omega
      · apply ih (T x) ((3*r+23)/2) (3*k) _ _ i (by omega) he
        · unfold Ciclo at *
          omega
        · rw [Nat.mul_assoc (8*3^10), Nat.mul_left_comm (2^h) 3]
          unfold T
          split <;> omega

theorem diez_no_bastan (h : Nat) :
    ∃ x, x ≥ 3 ∧ x % 3 ≠ 0 ∧ ∀ c, ¬ Visita x h 10 c := by
  have existe : ∃ x, x ≥ 3 ∧ 23*x = 5 + 8*3^10*2^h*12^h := by
    induction h with
    | zero => exact ⟨20539, by decide⟩
    | succ h ih =>
      obtain ⟨x,hx,e⟩ := ih
      refine ⟨24*x-5, by omega, ?_⟩
      rw [Nat.mul_assoc (8*3^10), ← Nat.mul_pow] at e
      rw [Nat.mul_assoc (8*3^10), ← Nat.mul_pow, Nat.pow_succ]
      omega
  obtain ⟨x,hx,e⟩ := existe
  refine ⟨x,hx,?_,?_⟩
  · rw [Nat.mul_assoc (8*3^10)] at e
    omega
  · rintro c ⟨m,i,j,hm,_,hi,hj,he⟩
    exact ventana23 h x 5 (12^h) (Or.inl rfl) e i j m hi hj hm he

/-- Comprobación independiente en enteros de la cota del otro reloj. -/
def sinOrigen (c : Nat) : Nat → Nat → Bool
  | 0, y => decide (y%8 ≠ 7 ∨ c < y)
  | j+1, y => decide (y%8 ≠ 7 ∨ c < y) && sinOrigen c j (2*y) &&
      (decide (y%3 ≠ 2) || sinOrigen c j ((2*y-1)/3))

theorem sinOrigen_bien (c d y : Nat) (h : sinOrigen c d y = true)
    (j m : Nat) (hj : j ≤ d) (hm : m%8 = 7) (hc : m ≤ c)
    (he : iterar j m = y) : False := by
  induction d generalizing j y with
  | zero =>
    rw [show j = 0 by omega, iterar] at he
    simp [sinOrigen] at h
    omega
  | succ d ih =>
    simp only [sinOrigen, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero =>
      rw [iterar] at he
      omega
    | succ j =>
      rw [sumar j 1, iterar, iterar] at he
      unfold T at he
      split at he
      · exact ih _ h.1.2 j (by omega) (by omega)
      · exact ih _ (h.2.resolve_left (by omega)) j (by omega) (by omega)

theorem veinte_no_bastan : ¬ Visita 32601889 20 11 (2*32601889+1) := by
  have h : ∀ i : Fin 21, sinOrigen 65203779 11 (iterar i.val 32601889) = true := by
    decide +kernel
  rintro ⟨m,i,j,hm,hc,hi,hj,he⟩
  exact sinOrigen_bien _ _ _ (h ⟨i, by omega⟩) j m hj hm hc he.symm

theorem veintiuno : iterar 21 32601889 = iterar 9 214903 ∧
    iterar 9 214903 = 101996 := by decide +kernel

/-- Los tres orígenes asociados al mismo vértice. -/
theorem enlace (k : Nat) : iterar 4 (16*k+11) = Copa.P k ∧
    iterar 5 (32*k+23) = Copa.P k ∧ 16*k+11 < Copa.P k ∧
    Copa.P k < 32*k+23 := by
  rw [show 16*k+11 = 11+2^4*k by omega, show 32*k+23 = 23+2^5*k by omega,
      trasladar, trasladar]
  unfold Copa.P
  rw [show peso 4 11 = 3 by decide, show peso 5 23 = 3 by decide,
      show iterar 4 11 = 20 by decide, show iterar 5 23 = 20 by decide]
  omega

/-- Bajo la condición de unicidad probada en la nota, la arista a CUALQUIER
    índice menor se retrasa. Los relojes para el menor y para P(k) son libres. -/
theorem bloqueoP (k h d : Nat)
    (unico : ∀ m i j, m%8 = 7 → m ≤ 32*k+23 → i ≤ h+4 → j ≤ d+5 →
      iterar i (16*k+11) = iterar j m → m = 32*k+23) :
    ∀ t i j, t < k → i ≤ h → j ≤ d → iterar i (Copa.P k) ≠ iterar j (Copa.P t) := by
  intro t i j ht hi hj he
  have hu := unico (32*t+23) (4+i) (5+j) (by omega) (by omega) (by omega) (by omega)
    (by rw [sumar, sumar 5, (enlace k).1, (enlace t).2.1, he])
  omega

end TresUnos
#print axioms TresUnos.diez_no_bastan
#print axioms TresUnos.veinte_no_bastan
#print axioms TresUnos.veintiuno
#print axioms TresUnos.enlace
#print axioms TresUnos.bloqueoP
