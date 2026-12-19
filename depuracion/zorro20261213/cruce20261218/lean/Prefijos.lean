import Level.Descent.Density.Read

/-!
  Ratón y Leonas. Generalización del empaquetado de Rahil Banthia
  (Density.Bits, Pack y Read, 13d5a773). El origen puede ser una progresión,
  el coste inicial puede ser distinto de cero y el corte cambia en cada fila.
  La unidad de conteo es un residuo binario del parámetro, no un camino aleatorio.
-/
namespace Prefijos
open Finset

structure Arbol where
  peso : ℕ → ℕ → ℕ
  periodo : ∀ n t i, i ≤ n → peso i (t + 2^n) = peso i t
  par : ∀ n t, (peso (n+1) t = peso n t ∧ peso (n+1) (t+2^n) = peso n t+1) ∨
      (peso (n+1) t = peso n t+1 ∧ peso (n+1) (t+2^n) = peso n t)

variable (a : Arbol) (c : ℕ → ℕ)

def Pasa (n t : ℕ) : Prop := ∀ i ∈ range n, c (i+1) ≤ a.peso (i+1) t

instance (n t : ℕ) : Decidable (Pasa a c n t) := by unfold Pasa; infer_instance

def vivos (n : ℕ) := (range (2^n)).filter (Pasa a c n)

theorem paso (n t : ℕ) :
    Pasa a c (n+1) t ↔ Pasa a c n t ∧ c (n+1) ≤ a.peso (n+1) t := by
  simp only [Pasa, range_add_one, forall_mem_insert, and_comm]

theorem volver (n t : ℕ) : Pasa a c n (t+2^n) ↔ Pasa a c n t := by
  unfold Pasa
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [a.periodo n t (i+1) (mem_range.mp hi)]

theorem ramas {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ t ∈ vivos a c (n+1), f (a.peso (n+1) t) =
      ∑ t ∈ vivos a c n, ((if c (n+1) ≤ a.peso n t then f (a.peso n t) else 0) +
        (if c (n+1) ≤ a.peso n t + 1 then f (a.peso n t + 1) else 0)) := by
  rw [vivos, sum_filter, pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib,
      vivos, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.add_comm (2^n)]
  simp only [paso, volver]
  rcases a.par n t with ⟨h,e⟩|⟨h,e⟩ <;> by_cases s : Pasa a c n t <;> simp [h,e,s,add_comm]

def paquete (B w : ℕ) : ℕ → ℕ
  | 0 => B ^ w
  | n+1 =>
    let M := B ^ c (n+1)
    (paquete B w n * (1+B) / M) * M

theorem limite (n : ℕ) : #(vivos a c n) ≤ 2^n :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem valor (n B : ℕ) (hB : 2^n < B) :
    paquete c B (a.peso 0 0) n = ∑ t ∈ vivos a c n, B ^ a.peso n t := by
  induction n with
  | zero =>
    have e : Pasa a c 0 0 := by simp [Pasa]
    simp [paquete,vivos,filter_singleton,e]
  | succ n ih =>
    have hpos := (show 0 < 2^(n+1) by positivity).trans hB
    have hb : 2^n < B := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans_lt hB
    let f (j : ℕ) := if c (n+1) ≤ j then 0 else B ^ j
    let R := ∑ t ∈ vivos a c n, (f (a.peso n t) + f (a.peso n t + 1))
    let S := ∑ t ∈ vivos a c (n+1), B ^ a.peso (n+1) t
    let M := B ^ c (n+1)
    have total : (∑ t ∈ vivos a c n, B ^ a.peso n t) * (1+B) = S + R := by
      unfold S R
      rw [ramas a c n (fun j => B^j), ← sum_add_distrib, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_add, mul_one, ← pow_succ]
      unfold f
      split_ifs <;> omega
    have hR : R < M := by
      by_cases h : c (n+1) = 0
      · simp [R,M,f,h]
      let k := c (n+1)-1
      have he (j : ℕ) : f j ≤ B^k := by
        unfold f
        split
        · omega
        · exact Nat.pow_le_pow_right hpos (by unfold k; omega)
      calc
        R ≤ ∑ _ ∈ vivos a c n, (B^k + B^k) := sum_le_sum fun _ _ => Nat.add_le_add (he _) (he _)
        _ = #(vivos a c n) * 2 * B^k := by simp [two_mul, mul_assoc]
        _ < B * B^k := Nat.mul_lt_mul_of_pos_right
          ((Nat.mul_le_mul_right _ (limite a c n)).trans_lt (by rwa [← pow_succ])) (pow_pos hpos _)
        _ = M := by unfold M; rw [← pow_succ', show k+1=c (n+1) by unfold k; omega]
    have hS : M ∣ S := by
      refine dvd_sum fun t ht => pow_dvd_pow B ?_
      exact (mem_filter.mp ht).2 n (mem_range.mpr (by omega))
    rw [paquete, ih hb, total]
    change (S + R) / M * M = S
    obtain ⟨u,hu⟩ := hS
    rw [hu, Nat.mul_add_div (by unfold M; positivity), Nat.div_eq_of_lt hR, add_zero, mul_comm]

theorem lectura {C n : ℕ} (hC : 2^n < C) :
    paquete c (C+1) (a.peso 0 0) n % C = #(vivos a c n) := by
  have h : ∀ S : Finset ℕ, (∑ t ∈ S, (C+1)^a.peso n t) ≡ #S [MOD C] := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i S hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi, Nat.add_comm #S]
      have e : C+1 ≡ 1 [MOD C] := by simp [Nat.ModEq]
      exact ((e.pow _).add ih).trans (by simp [Nat.ModEq])
  rw [valor a c _ _ (by omega)]
  exact (show _ = _ from h _).trans (Nat.mod_eq_of_lt ((limite a c n).trans_lt hC))

#print axioms ramas
#print axioms valor
#print axioms lectura
end Prefijos
