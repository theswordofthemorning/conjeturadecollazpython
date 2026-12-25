import ElMismoEntero

/-!
Vicuñas. El corolario 9 con aritmética de enteros.
La tabla de presupuesto s sólo anota 2, ..., s. En una tabla vacía con s=0
se usa 1 como centinela. La fracción W se enuncia para s ≥ 1.
-/
namespace Vicunas.Navidad

open Classical
noncomputable section

/-- Mayor prefijo resuelto más uno, con fecha tope n para los nombres. -/
def lista (P : Nat → Prop) : Nat → Nat
  | 0 => 1
  | n+1 => if lista P n = n+1 ∧ (n+1 < 2 ∨ P (n+1)) then n+2 else lista P n

theorem tope_lista (P : Nat → Prop) (n : Nat) : lista P n ≤ n+1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [lista]; split <;> omega

theorem lee (P : Nat → Prop) (b n : Nat) :
    b < lista P n ↔ b ≤ n ∧ Prefijo P b := by
  induction n generalizing b with
  | zero =>
    rw [lista]
    constructor
    · exact fun h => ⟨by omega,fun x hx u => by omega⟩
    · rintro ⟨h,_⟩; omega
  | succ n ih =>
    have t := tope_lista P n
    rw [lista]
    by_cases c : b ≤ n
    · rw [← show (b < lista P n) ↔ b ≤ n+1 ∧ Prefijo P b by
        rw [ih b]; exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨c,h.2⟩⟩]
      split <;> omega
    by_cases d : b = n+1
    · subst b
      have e := (show n < lista P n ↔ n ≤ n ∧ Prefijo P n from ih n)
      split
      · rename_i h
        refine ⟨fun _ => ⟨Nat.le_refl _,fun x hx u => ?_⟩,fun _ => by omega⟩
        by_cases z : x = n+1
        · subst x; exact h.2.resolve_left (by omega)
        · exact (e.mp (by omega)).2 x hx (by omega)
      · rename_i h
        refine ⟨fun _ => by omega,fun g => False.elim (h ⟨?_,?_⟩)⟩
        · have l := e.mpr ⟨Nat.le_refl _,fun x hx u => g.2 x hx (by omega)⟩
          omega
        · by_cases z : 2 ≤ n+1
          · exact Or.inr (g.2 (n+1) z (Nat.le_refl _))
          · exact Or.inl (by omega)
    · split <;> omega

variable {E : Test}
def pendiente (E : Test) (s : Nat) := lista (E s) s

theorem no_retrocede (a : Admisible E) {s t : Nat} (u : s ≤ t) :
    pendiente E s ≤ pendiente E t := by
  apply Nat.le_of_not_gt
  intro h
  have g := (lee _ _ _).mp h
  have z : pendiente E t < pendiente E t :=
    (lee (E t) (pendiente E t) t).mpr
      ⟨Nat.le_trans g.1 u,fun x hx l => a.persiste hx u (g.2 x hx l)⟩
  exact (Nat.lt_irrefl _ z)

theorem sobrepasa (a : Admisible E) (b : Nat) :
    (∃ t, ∀ s ≥ t, b < pendiente E s) ↔ Prefijo Llega b := by
  rw [← prefijo_equivalente a]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t, ((lee _ _ _).mp (h t (Nat.le_refl _))).2⟩
  · rintro ⟨t,h⟩
    exact ⟨max b t,fun s u =>
      (lee _ _ _).mpr ⟨by omega,fun x hx l => a.persiste hx (by omega) (h x hx l)⟩⟩

theorem se_estabiliza (a : Admisible E) {m : Nat} (p : 2 ≤ m) :
    (∃ t, ∀ s ≥ t, pendiente E s = m) ↔ Primero Llega m := by
  rw [corte, ← sobrepasa a, ← sobrepasa a]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨p,⟨t,fun s u => by rw [h s u]; omega⟩,?_⟩
    rintro ⟨k,v⟩
    have l := v (max t k) (Nat.le_max_right _ _)
    rw [h _ (Nat.le_max_left _ _)] at l
    exact Nat.lt_irrefl _ l
  · rintro ⟨_,⟨t,h⟩,g⟩
    refine ⟨t,fun s u => ?_⟩
    have l := h s u
    by_cases v : m < pendiente E s
    · exact False.elim (g ⟨s,fun k w => Nat.lt_of_lt_of_le v (no_retrocede a w)⟩)
    · omega

/-- Para n ≥ 1 es el numerador de W a denominador 2^(n-1).
Al avanzar una página se duplica el numerador y, si se ganó el nuevo
nombre, se resta una unidad. El 1 inicial incluye la cola no leída. -/
def cuenta (P : Nat → Prop) : Nat → Nat
  | 0 => 1
  | n+1 => 2 * cuenta P n - if n+1 < 2 ∨ P (n+1) then 1 else 0

theorem pesos (P : Nat → Prop) (n : Nat) :
    2^(n+1-lista P n) < 2*cuenta P n ∧ cuenta P n ≤ 2^(n+1-lista P n) := by
  induction n with
  | zero => rw [lista, cuenta]; decide
  | succ n ih =>
    have u := tope_lista P n
    rw [lista, cuenta]
    by_cases e : lista P n = n+1
    · rw [e, Nat.sub_self, Nat.pow_zero] at ih
      rw [e]
      by_cases b : n+1 < 2 ∨ P (n+1)
      · rw [ite_eq_left ⟨rfl,b⟩, ite_eq_left b, Nat.sub_self, Nat.pow_zero]
        omega
      · rw [ite_eq_right (fun h => b h.2), ite_eq_right b, show n+1+1-(n+1) = 1 by omega,
            Nat.pow_one]
        omega
    · rw [ite_eq_right (fun h => e h.1), show n+1+1-lista P n = n+1-lista P n+1 by omega,
          Nat.pow_succ]
      have even : ∃ k, 2^(n+1-lista P n) = k*2 := by
        have v : n+1-lista P n = (n-lista P n)+1 := by omega
        exact ⟨2^(n-lista P n), by rw [v, Nat.pow_succ]⟩
      obtain ⟨k,hk⟩ := even
      split <;> omega

/-- La condición entera es W_E(s) ≤ 1/2^b. -/
def MasaPequena (E : Test) (s b : Nat) :=
  2^(b+1) * cuenta (E s) s ≤ 2^s

theorem entre_dos (E : Test) (s b : Nat) :
    (b+1 < pendiente E s → MasaPequena E s b) ∧
    (MasaPequena E s b → b < pendiente E s) := by
  unfold pendiente MasaPequena
  have h := pesos (E s) s
  have u := tope_lista (E s) s
  constructor
  · intro w
    refine Nat.le_trans (Nat.mul_le_mul_left _ h.2) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro w
    by_cases v : b < lista (E s) s
    · exact v
    exfalso
    have z : 2^s ≤ 2^(b+(s+1-lista (E s) s)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at z
    have k := Nat.mul_lt_mul_of_pos_left h.1 (show 0 < 2^b from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc, ← Nat.pow_succ] at k
    exact Nat.not_lt_of_ge w (Nat.lt_of_le_of_lt z k)

theorem masa_iff (a : Admisible E) :
    (∀ b, ∃ t, 1 ≤ t ∧ ∀ s ≥ t, MasaPequena E s b) ↔
      ∀ x, 0 < x → Llega x := by
  constructor
  · intro h x p
    by_cases e : x = 1
    · exact ⟨0,e⟩
    obtain ⟨t,_,l⟩ := h x
    have f := (sobrepasa a x).mp ⟨t, fun s u => (entre_dos E s x).2 (l s u)⟩
    exact f x (by omega) (Nat.le_refl _)
  · intro h b
    obtain ⟨t,g⟩ := (sobrepasa a (b+1)).mpr (fun x p _ => h x (by omega))
    exact ⟨t+1,by omega,fun s l => (entre_dos E s b).1 (g s (by omega))⟩

theorem agenda_identica (E A : Test) (s : Nat) :
    pendiente (Programado E A) s = pendiente E s ∧
    cuenta (Programado E A s) s = cuenta (E s) s := by
  have h (n : Nat) (u : n ≤ s) :
      lista (Programado E A s) n = lista (E s) n ∧
      cuenta (Programado E A s) n = cuenta (E s) n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      obtain ⟨i,j⟩ := ih (by omega)
      rw [lista, lista, cuenta, cuenta, i, j, misma_tabla A u]
      exact ⟨rfl,rfl⟩
  exact h s (Nat.le_refl _)

#print axioms lee
#print axioms no_retrocede
#print axioms sobrepasa
#print axioms se_estabiliza
#print axioms pesos
#print axioms entre_dos
#print axioms masa_iff
#print axioms agenda_identica

end
end Vicunas.Navidad
