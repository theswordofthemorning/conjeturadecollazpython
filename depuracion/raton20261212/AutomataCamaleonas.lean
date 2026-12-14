/- Los candidatos son las fases disponibles para el próximo bit. -/
import RealizarCamaleonas

namespace Camaleonas
open Salidas TresUnos CambiosFantasma
open PuenteFases (F)

abbrev Estado := Fin 29
abbrev Palabra := List Bool

structure Fila where
  opciones : List Nat
  par : Estado
  impar : Estado
  a : Int
  b : Int
  c : Int
  d : Int

def fila (s : Fin 29) : Fila :=
  match s.val with
  | 0 => ⟨[], 1, 2, 0, 0, 0, 0⟩
  | 1 => ⟨[5, 17, 34, 41, 68], 3, 4, 2, 4, 0, 1⟩
  | 2 => ⟨[1, 7, 10, 25, 37, 55, 61, 82, 91, 136], 5, 6, 1, 7, 1, 3⟩
  | 3 => ⟨[17, 34], 7, 8, 1, -3, -2, -2⟩
  | 4 => ⟨[7, 25, 61], 1, 9, 0, 3, 0, 0⟩
  | 5 => ⟨[5, 41, 68], 10, 11, 0, 0, -1, 0⟩
  | 6 => ⟨[1, 10, 37, 55, 82, 91, 136], 5, 12, -1, 6, 1, 2⟩
  | 7 => ⟨[17], 1, 8, 0, -10, -4, -5⟩
  | 8 => ⟨[25], 1, 13, -1, -4, -2, -3⟩
  | 9 => ⟨[10, 37, 91], 14, 15, -2, 2, 0, -1⟩
  | 10 => ⟨[34], 7, 2, -1, -7, -3, -3⟩
  | 11 => ⟨[7, 61], 1, 16, -2, -1, -1, -1⟩
  | 12 => ⟨[1, 55, 82, 136], 17, 18, -3, 5, 1, 1⟩
  | 13 => ⟨[37], 1, 19, -3, -5, -2, -4⟩
  | 14 => ⟨[5], 1, 20, -3, -5, -2, -4⟩
  | 15 => ⟨[55, 136], 21, 22, -4, 1, 0, -2⟩
  | 16 => ⟨[10, 91], 14, 23, -4, -2, -1, -2⟩
  | 17 => ⟨[41, 68], 10, 24, -4, -2, -1, -2⟩
  | 18 => ⟨[1, 82], 25, 26, -5, 4, 1, 0⟩
  | 19 => ⟨[55], 1, 22, -5, -6, -2, -5⟩
  | 20 => ⟨[7], 1, 27, -5, -6, -2, -5⟩
  | 21 => ⟨[68], 10, 2, -5, -6, -2, -5⟩
  | 22 => ⟨[82], 25, 2, -6, 0, 0, -3⟩
  | 23 => ⟨[136], 21, 2, -6, -3, -1, -3⟩
  | 24 => ⟨[61], 1, 28, -6, -3, -1, -3⟩
  | 25 => ⟨[41], 1, 24, -6, -3, -1, -3⟩
  | 26 => ⟨[1], 1, 26, -7, 3, 1, -1⟩
  | 27 => ⟨[10], 14, 2, -7, -7, -2, -6⟩
  | 28 => ⟨[91], 1, 23, -8, -4, -1, -4⟩
  | _ => ⟨[], 1, 2, 0, 0, 0, 0⟩

def bit (g : Nat) := decide (g%2=1)
def avanza (s : Estado) (b : Bool) := if b then (fila s).impar else (fila s).par
def cobra (s : Estado) (b : Bool) : Nat := if (avanza s b).val ≤ 2 then 1 else 0
def opciones (s : Estado) := (fila s).opciones
def origen (s : Estado) (b : Bool) := if cobra s b=1 then fases else opciones s

set_option maxHeartbeats 1500000 in
theorem reglas : ∀ s : Estado, ∀ b : Bool,
    cobra s b ≤ 1 ∧
    (cobra s b=1 ↔ ∀ g ∈ opciones s, bit g ≠ b) ∧
    (∀ g ∈ origen s b, bit g=b → F g ∈ opciones (avanza s b)) ∧
    (∀ h ∈ opciones (avanza s b), ∃ g ∈ origen s b, bit g=b ∧ F g=h) ∧
    opciones (avanza s b) ≠ [] ∧ (∀ g ∈ opciones s, g ∈ fases) := by
  decide +kernel

def fin : Estado → Palabra → Estado
  | s, [] => s
  | s, b::w => fin (avanza s b) w

def coste : Estado → Palabra → Nat
  | _, [] => 0
  | s, b::w => cobra s b + coste (avanza s b) w

def R (w : Palabra) := coste 0 w

theorem anexar (u v : Palabra) (s : Estado) :
    coste s (u++v) = coste s u + coste (fin s u) v ∧ fin s (u++v) = fin (fin s u) v := by
  induction u generalizing s with
  | nil => simp [coste,fin]
  | cons b w ih =>
    obtain ⟨h,k⟩ := ih (avanza s b)
    simp only [List.cons_append,coste,fin,h,k,Nat.add_assoc,and_self]

theorem antes (s : Estado) (b : Bool) : ∀ g ∈ opciones s, bit g=b → g ∈ origen s b := by
  intro g hg he
  have hn : cobra s b ≠ 1 := fun h => (reglas s b).2.1.mp h g hg he
  simpa only [origen,if_neg hn] using hg

theorem progresa {s t : Estado} (b : Bool) (h : opciones t ⊆ opciones s ∨ cobra s b=1) :
    cobra t b=0 → opciones (avanza t b) ⊆ opciones (avanza s b) := by
  intro hc z hz
  obtain ⟨g,hg,hb,rfl⟩ := (reglas t b).2.2.2.1 z hz
  simp only [origen,hc,if_neg (by decide : (0:Nat)≠1)] at hg
  apply (reglas s b).2.2.1 g _ hb
  rcases h with h|h
  · exact antes s b g (h hg) hb
  · rw [origen,if_pos h]
    exact (reglas t b).2.2.2.2.2 g hg

theorem compara (w : Palabra) (s t : Estado) :
    coste s w ≤ coste t w + 1 ∧ (opciones t ⊆ opciones s → coste s w ≤ coste t w) := by
  induction w generalizing s t with
  | nil => simp [coste]
  | cons b w ih =>
    obtain ⟨h₁,h₂⟩ := ih (avanza s b) (avanza t b)
    have ha := (reglas s b).1
    have hb := (reglas t b).1
    rw [coste,coste]
    constructor
    · by_cases h : cobra s b=1 ∧ cobra t b=0
      · have := h₂ (progresa b (.inr h.1) h.2)
        omega
      · omega
    intro hs
    by_cases ht : cobra t b=0
    · have := h₂ (progresa b (.inl hs) ht)
      have hn : cobra s b≠1 := by
        intro hh
        have := (reglas t b).2.1.mpr fun g hg => (reglas s b).2.1.mp hh g (hs hg)
        omega
      omega
    by_cases hu : cobra s b=0
    · omega
    have he : avanza s b=avanza t b := by
      have hr : ∀ a : Estado, ∀ i : Bool, cobra a i=1 → avanza a i=avanza 0 i := by decide +kernel
      rw [hr s b (by omega), hr t b (by omega)]
    rw [he]
    omega

theorem acotar (w : Palabra) (s : Estado) : coste s w ≤ R w :=
  (compara w s 0).2 (by change [] ⊆ opciones s; simp)

theorem juntar_palabras (u v : Palabra) :
    R v ≤ R (u++v) ∧ R (u++v) ≤ R u + R v := by
  change coste 0 v ≤ coste 0 (u++v) ∧ coste 0 (u++v) ≤ coste 0 u + coste 0 v
  rw [(anexar u v 0).1]
  have h := (compara v 0 (fin 0 u)).1
  have hc : coste (fin 0 u) v ≤ coste 0 v := acotar v _
  cases u with
  | nil => simp [coste,fin]
  | cons a u =>
    have hm : 1 ≤ coste 0 (a::u) := by
      rw [coste,show cobra 0 a=1 by cases a <;> rfl]; omega
    omega

#print axioms reglas
#print axioms compara
#print axioms juntar_palabras
end Camaleonas
