import CosteVisible

/-!
  Test de repetición por medias de un programa finito. En la rama
  periódica las medias están acotadas en toda muestra. Fuera de ella,
  incluso una progresión escogida tras N tiene media divergente si
  sus parámetros crecen como N elevado a o(1).
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
variable {A R : ℕ → ℕ}

theorem tope (h : repite x) : ∃ B, ∀ i : ℕ, collatz^[i] x≤B := by
  obtain ⟨i,j,hi,he⟩ := h
  refine ⟨(range j).sup (fun k => collatz^[k] x),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n j with h|h
    · exact le_sup (f:=fun k => collatz^[k] x) (mem_range.mpr h)
    have hu := ih (n-j+i) (by omega)
    rwa [Function.iterate_add_apply,he,←Function.iterate_add_apply,Nat.sub_add_cancel h] at hu

theorem acotado_visible (h : repite x) :
    ∃ B, ∀ M r N : ℕ, lectura x M r N≤B*N := by
  obtain ⟨B,hB⟩ := tope h
  have he (y : ℕ) : dato x y≤B := by
    by_cases hv : reconoce x y (Lector.largo y) (Lector.doble y)
    · obtain ⟨j,_,hj⟩ := (vale hv).2
      exact hj.trans (hB _)
    rw [dato,cobro,ite_eq_right hv]
    exact Nat.zero_le _
  refine ⟨B,fun M r N => ?_⟩
  exact (sum_le_sum (s:=range N) (fun i _ => he (M*i+r))).trans_eq
    (by rw [sum_const,smul_eq_mul,card_range,Nat.mul_comm])

theorem ilimitado (datos : Datos) (hx : 0<x) (h : ¬repite x) (C : ℕ) :
    ∀ᶠ s in muestras, C*s.N<lectura x s.M s.b s.N := by
  have hh : ¬∃ D, ∀ b, Bottom b → Identicos x b → b≤D := by
    rintro ⟨D,hD⟩
    exact h ((acotada hx).mpr ⟨D,fun b hb => hD b hb.1 hb.2⟩)
  let K := (2^424738:ℕ)
  obtain ⟨D,S,hc,hS⟩ := incontables hh (K*C+1)
  filter_upwards [varios (S:=S) (x:=x) datos (fun b hb =>
    ⟨(hS _ hb).1,(hS _ hb).2.1⟩),longitud] with s hs hp
  rw [hc,Nat.mul_comm s.N] at hs
  have hu := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (K*C)) hp).trans_le hs
  rw [Nat.mul_assoc] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

theorem divergente (datos : Datos) (hx : 0<x) (h : ¬repite x)
    (hs : Subpotencia A R) (C : ℕ) :
    ∀ᶠ N in atTop, C*N<lectura x (A N) (R N) N := by
  obtain ⟨L,hL,hg⟩ := concreta (ilimitado datos hx h C)
  filter_upwards [hg,hs L hL] with N hn hp
  exact hn _ _ hp.1 hp.2.1 hp.2.2

theorem decision (datos : Datos) (hx : 0<x) (hs : Subpotencia A R) :
    repite x ↔ ∃ C : ℕ, ∀ L : ℕ, ∃ N≥L, lectura x (A N) (R N) N ≤ C*N := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := acotado_visible h
    exact ⟨B,fun N => ⟨N,le_rfl,hB _ _ _⟩⟩
  rintro ⟨C,hC⟩
  by_contra h
  obtain ⟨L,hL⟩ := eventually_atTop.mp (divergente datos hx h hs C)
  obtain ⟨N,hN,hc⟩ := hC L
  exact (hL N hN).not_ge hc

#print axioms tope
#print axioms acotado_visible
#print axioms ilimitado
#print axioms divergente
#print axioms decision
end
end Futuro
