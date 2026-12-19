import Prefijos
import Level.Descent.Thresholds.AffineAllowance

/-!
  Ratón y Leonas. Contar las filas de la barrera antes de pagar la cola.
  La segunda componente de avance contiene la suma exacta hasta la fila anterior,
  expresada con denominador común 2^(n+k). La primera guarda la fila siguiente.
-/
namespace Tramos
open Finset Prefijos CollatzLocal.Descent CollatzLocal.Descent.Record
open CollatzLocal.Rival CollatzLocal.Slide

def binario : Arbol where
  peso n x := oddCount x n
  periodo n t i hi := count_period t n i hi
  par n t := by
    rw [count_step, oddCount]
    unfold advance
    omega

def minimo (b j : ℕ) := (27*j+43-b)/43

theorem equivalencia (b n t : ℕ) :
    Pasa binario (minimo b) n t ↔ Affine.Clear b n t := by
  simp only [Pasa, minimo, binario, Affine.Clear, mem_range]
  constructor
  · rintro h (_|j) hj hle
    · omega
    specialize h j (by omega)
    omega
  · intro h i hi
    have := h (i+1) (by omega) hi
    omega

theorem mismos (b n : ℕ) : vivos binario (minimo b) n = Affine.live b n := by
  ext t
  simp only [vivos,Affine.live,mem_filter,equivalencia]

def avance (b B n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (paquete (minimo b) B 0 n, 0)
  | k+1 =>
    let (P,D) := avance b B n k
    let M := B ^ minimo b (n+k+1)
    ((P*(1+B)/M)*M, 2*(D + P%(B-1)))

theorem fila (b B n k : ℕ) :
    (avance b B n k).1 = paquete (minimo b) B 0 (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [avance, Nat.add_succ, paquete, ih]
    rfl

noncomputable def prob (b j : ℕ) : ℝ := ((Affine.live b j).card : ℝ) / 2^j

theorem cuenta (b n k C : ℕ) (hc : 2^(n+k) < C) :
    (∑ i ∈ Ico n (n+k), prob b i) =
      ((avance b (C+1) n k).2 : ℝ) / 2^(n+k) := by
  induction k with
  | zero => simp [avance]
  | succ k ih =>
    rw [← Nat.add_assoc] at hc ⊢
    have h : 2^(n+k) < C :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans_lt hc
    have e := lectura binario (minimo b) h
    rw [mismos] at e
    change paquete (minimo b) (C+1) 0 (n+k) % C = _ at e
    rw [sum_Ico_succ_top (by omega), ih h, avance]
    simp only [fila,Nat.add_sub_cancel,e,prob, Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [pow_succ]
    field_simp

def pago (b n k : ℕ) := (avance b (2^(n+k+2)) n k).2

theorem exacto (b n k : ℕ) :
    (∑ i ∈ Ico n (n+k), prob b i) = (pago b n k : ℝ) / 2^(n+k) := by
  have h : 2^(n+k) < 2^(n+k+2)-1 := by
    have : 0 < 2^(n+k) := by positivity
    rw [pow_add _ (n+k) 2]
    omega
  have e := cuenta b n k _ h
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at e

variable {b n k : ℕ} {S : Finset ℕ}

theorem octava (h : ∀ z ∈ S, 0 < z ∧ Nat.log 2 z = n+4 ∧ z%3 ≠ 0 ∧ Affine.Clear b n z) :
    harm S ≤ 0.494 * prob b n := by
  have ing (z : ℕ) (hz : z ∈ S) : z % 2^n ∈ Affine.live b n :=
    Affine.rem (h z hz).2.2.2
  have hm (a : ℕ) (_ : a ∈ Affine.live b n) :
      harm (S.filter (fun z => z % 2^n = a)) ≤ 0.494 / 2^n := by
    refine price_block (fun z hz => ?_) (fun _ hz => (mem_filter.mp hz).2)
    obtain ⟨hp,hl,hr,_⟩ := h z (mem_filter.mp hz).1
    exact ⟨(rank_bounds hp hl).1,(rank_bounds hp hl).2,hr⟩
  exact (harm_total _ ing hm).trans_eq (by unfold prob; ring)

theorem intervalo
    (h : ∀ z ∈ S, 2^(n+4) ≤ z ∧ z < 2^(n+k+4) ∧ z%3 ≠ 0 ∧ ∀ m, Affine.Clear b m z) :
    harm S ≤ 0.494 * ((pago b n k : ℝ) / 2^(n+k)) := by
  let r (z : ℕ) := Nat.log 2 z - 4
  have rango (z : ℕ) (hz : z ∈ S) : r z ∈ Ico n (n+k) := by
    obtain ⟨hl,hu,_⟩ := h z hz
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
    have := Nat.log_lt_of_lt_pow (by omega : z ≠ 0) hu
    rw [mem_Ico]
    unfold r
    omega
  rw [harm_groups r rango, ← exacto, mul_sum]
  refine sum_le_sum fun j _ => octava ?_
  intro z hz
  obtain ⟨hm,hr⟩ := mem_filter.mp hz
  obtain ⟨hl,_,ht,hc⟩ := h z hm
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  unfold r at hr
  exact ⟨lt_of_lt_of_le (by positivity) hl, by omega, ht, hc j⟩

#print axioms equivalencia
#print axioms exacto
#print axioms intervalo
end Tramos
