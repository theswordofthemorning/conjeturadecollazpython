import SaltoTipico

/-!
  Una sola cota para un conjunto finito de tests sobre el mismo origen.
  Se conserva la longitud de la palabra necesaria para ejecutarlos.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

variable {P : ℕ → Prop} {H : ℕ → ℕ → Prop}

def Ley (k : ℕ) (P : ℕ → Prop) (u : ℝ) :=
  (∀ n x, P (2^k*n+x) ↔ P x) ∧ mediaB k (marca P) ≤ u

theorem Ley.localiza (h : Ley k P u) : Local k (marca P) :=
  fun n x => if_congr (h.1 n x) rfl rfl

theorem Ley.sube (h : Ley k P u) (hv : u≤v) : Ley k P v := ⟨h.1,h.2.trans hv⟩

theorem Ley.mueve (h : Ley k P u) (ht : i+k≤m) :
    Ley m (fun x => P (iterar i x)) u := by
  have he := h.localiza.lee i
  constructor
  · intro n x
    have h0 := he.alarga ht n x
    by_cases h1 : P (iterar i (2^m*n+x)) <;> by_cases h2 : P (iterar i x) <;>
      simp [marca,h1,h2] at h0 ⊢
  change mediaB m (fun x => marca P (iterar i x)) ≤ u
  rw [he.sube ht,desplaza h.localiza]
  exact h.2

theorem union {α : Type} {Q : α → ℕ → Prop} (S : Finset α)
    (h : ∀ j∈S, Ley k (Q j) u) : Ley k (fun x => ∃ j∈S, Q j x) (#S*u) := by
  constructor
  · intro n x
    exact exists_congr (fun j => and_congr_right (fun hj => (h j hj).1 n x))
  have hp (j : α) (x : ℕ) : 0≤marca (Q j) x := by
    unfold marca
    split <;> norm_num
  apply le_trans (cobrar (f:=fun x => ∑ j∈S, marca (Q j) x)
    (fun x => sum_nonneg (fun j _ => hp j x)) (fun x hx => ?_) k)
  · have hu := sum_le_sum (s:=S) (fun j hj => (h j hj).2)
    simp only [mediaB,←sum_div,sum_const,nsmul_eq_mul] at hu
    unfold mediaB
    rw [sum_comm]
    exact hu
  obtain ⟨j,hj,hx⟩ := hx
  have ht := single_le_sum (f:=fun r => marca (Q r) x) (fun r _ => hp r x) hj
  simpa only [marca,hx,ite_true] using ht

theorem rara_ley (h : ∀ k, Ley k (H k) (2*(1/((k:ℝ)+1)^2))) :
    rara H :=
  ⟨fun k => (h k).localiza, Summable.of_nonneg_of_le (fun k => by rw [proporcion]; positivity)
    (fun k => (h k).2) Juego.cuadrados⟩

def intervalos (k : ℕ) := {p ∈ range (k+1) ×ˢ range (k+1) | 0<p.2 ∧ p.1+p.2≤k}

theorem entrada {p : ℕ × ℕ} : p∈intervalos k ↔ 0<p.2 ∧ p.1+p.2≤k := by
  rw [intervalos,mem_filter,mem_product,mem_range,mem_range]
  omega

theorem tamanos (k : ℕ) : #(intervalos k) ≤ (k+1)^2 := by
  apply (card_filter_le ..).trans
  rw [card_product,card_range,sq]

theorem reducir {Q : ℕ × ℕ → ℕ → Prop}
    (h : ∀ p∈intervalos k, Ley p.2 (Q p) (2*(1/((k:ℝ)+1)^4))) :
    Ley k (fun x => ∃ p∈intervalos k, Q p (iterar p.1 x)) (2*(1/((k:ℝ)+1)^2)) := by
  have hu := Baile.union (k:=k) (Q:=fun p x => Q p (iterar p.1 x)) (intervalos k)
    (fun p hp => (h p hp).mueve (entrada.mp hp).2)
  apply hu.sube
  have ht : (#(intervalos k):ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast tamanos k
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  field_simp
  exact le_of_eq (by ring)

#print axioms Ley.localiza
#print axioms Ley.sube
#print axioms Ley.mueve
#print axioms union
#print axioms rara_ley
#print axioms entrada
#print axioms tamanos
#print axioms reducir
end
end Baile
