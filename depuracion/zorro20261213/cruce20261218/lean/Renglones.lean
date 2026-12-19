import Rastros
import CensoExacto

/-!
  Ratón y Leonas. Sumar las fichas vivas en los 6800 padres.
  Unidades de t módulo 2^n, sin promediar el último signo.
-/
namespace Letras
open Finset Raices

def valor (F : Ficha → ℕ) : Option Ficha → ℕ
  | none => 0
  | some f => F f

def masa (n : ℕ) (F : Ficha → ℕ) :=
  ∑ r ∈ padres, ∑ t ∈ range (2^n), valor F (ciclo r t n)

theorem agregar (n : ℕ) (F G : Ficha → ℕ) :
    masa n (fun f => F f + G f) = masa n F + masa n G := by
  unfold masa
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  cases ciclo r t n <;> rfl

theorem escalar (n B : ℕ) (F : Ficha → ℕ) :
    masa n (fun f => B*F f) = B*masa n F := by
  unfold masa
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  cases ciclo r t n <;> simp [valor]

theorem a_lo_sumo (n K : ℕ) {F : Ficha → ℕ} (h : ∀ f, F f ≤ K) :
    masa n F ≤ 6800 * 2^n * K := by
  calc
    _ ≤ ∑ _ ∈ padres, ∑ _ ∈ range (2^n), K := by
      refine sum_le_sum fun r _ => sum_le_sum fun t _ => ?_
      cases ciclo r t n with
      | none => exact Nat.zero_le _
      | some f => exact h _
    _ = _ := by simp [cuantos,mul_assoc]

def reparte (j : ℕ) (F : Ficha → ℕ) (f : Ficha) :=
  valor F (paso j f false) + valor F (paso j f true)

set_option maxRecDepth 5000 in
theorem sucesor_fila (r n : ℕ) (F : Ficha → ℕ) :
    (∑ t ∈ range (2^(n+1)), valor F (ciclo r t (n+1))) =
    ∑ t ∈ range (2^n), valor (reparte (16+n) F) (ciclo r t n) := by
  rw [pow_succ,Nat.mul_two,sum_range_add,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.add_comm (2^n),ciclo,ciclo,periodo le_rfl,cambia]
  cases ciclo r t n <;> cases letra r t n <;> simp [reparte,valor,add_comm]

theorem sucesor (n : ℕ) (F : Ficha → ℕ) :
    masa (n+1) F = masa n (reparte (16+n) F) := by
  unfold masa
  exact sum_congr rfl fun r _ => sucesor_fila r n F

def pesos (B : ℕ) (P : Ficha → Bool) (f : Ficha) := if P f then B^f.w else 0
def guarda (B p X : ℕ) := X / (B^p) * B^p
def desde (P : Ficha → Bool) (p : ℕ) (f : Ficha) := P f && decide (p≤f.w)
def hasta (P : Ficha → Bool) (p : ℕ) (f : Ficha) := P f && decide (f.w<p)

theorem partir (P : Ficha → Bool) (n B p : ℕ) :
    masa n (pesos B (desde P p)) + masa n (pesos B (hasta P p)) = masa n (pesos B P) := by
  rw [← agregar]
  apply congrArg (masa n)
  funext f
  by_cases h : p ≤ f.w
  · simp [desde,hasta,pesos,h,not_lt.mpr h]
  · simp [desde,hasta,pesos,h,lt_of_not_ge h]

theorem cortar (P : Ficha → Bool) {n B : ℕ} (p : ℕ) (hb : 6800 * 2^n < B) :
    masa n (pesos B (desde P p)) = guarda B p (masa n (pesos B P)) := by
  have b : 0 < B := by omega
  have hu : masa n (pesos B (hasta P p)) < B^p := by
    cases p with
    | zero =>
      have a := a_lo_sumo n 0 (F:=pesos B (hasta P 0)) (by simp [pesos,hasta])
      simpa using Nat.lt_succ_of_le (show masa n (pesos B (hasta P 0)) ≤ 0 by simpa using a)
    | succ p =>
      rw [pow_succ']
      refine lt_of_le_of_lt (a_lo_sumo n (B^p) ?_) (Nat.mul_lt_mul_of_pos_right hb (pow_pos b p))
      intro f
      unfold pesos
      split
      · rename_i h
        simp [hasta] at h
        exact Nat.pow_le_pow_right b h.2
      · omega
  have hd : B^p ∣ masa n (pesos B (desde P p)) := by
    refine dvd_sum fun r _ => dvd_sum fun t _ => ?_
    cases ciclo r t n with
    | none => exact dvd_zero _
    | some f =>
      simp only [valor,pesos]
      split
      · rename_i h
        simp [desde] at h
        exact pow_dvd_pow B h.2
      · exact dvd_zero _
  unfold guarda
  rw [← partir P n B p]
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hu,add_zero,mul_comm]

theorem quitar (P : Ficha → Bool) {n B : ℕ} (p : ℕ) (hb : 6800 * 2^n < B) :
    masa n (pesos B (hasta P p)) = masa n (pesos B P) - guarda B p (masa n (pesos B P)) := by
  rw [← cortar P _ hb,← partir P n B p,Nat.add_sub_cancel_left]

#print axioms sucesor
#print axioms cortar
#print axioms quitar
end Letras
