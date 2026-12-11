import VicunasCorte
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace CompresionPorEscalas
open VicunasMenores

/-- Los puntos de un mismo peso, procedentes de dos bloques diádicos contiguos,
caben en un intervalo de longitud doble de tres elevado a ese peso. -/
theorem banda {k n u s : ℕ} (hi : 2^k*u≤n) (hs : S k n=s)
    (hf : n<2^k*(u+2)) :
    3^s*u ≤ I k n ∧ I k n < 3^s*(u+2) := by
  have ha := (aditivo k n).1
  rw [hs] at ha
  have hb := (Nat.mul_le_mul_left (3^s) hi).trans ha
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=2^k) _ (by positivity)
    simpa only [mul_left_comm,mul_assoc,mul_comm] using hb
  · simpa only [hs] using techo k n (u+2) hf

/-- Etiqueta exacta en cualquier bloque trasladado y separación de bloques. -/
theorem etiqueta {k x : ℕ} (hx : x<2^k) (u : ℕ) :
    (I k (x+2^k*u), S k (x+2^k*u))=(I k x+3^(S k x)*u, S k x) ∧
    I k x<3^(S k x) := by
  obtain ⟨hi,hs⟩ := traslado k x u
  exact ⟨by rw [hi,hs], by simpa using techo k x 1 (by simpa using hx)⟩

def cuenta (k b : ℕ) : ℕ :=
  ((Finset.range (2^k)).image (fun i => (I k (b+i),S k (b+i)))).card

/-- Todas las posiciones del corte en ancho 16, incluida una que alcanza el máximo. -/
theorem maximo_dieciseis : (∀ r : Fin 16, cuenta 4 r ≤ 13) ∧ cuenta 4 3=13 := by
  decide +kernel

set_option exponentiation.threshold 50000 in
/-- Sólo se usan comparaciones de enteros en las dos elecciones de parámetros. -/
theorem certificados :
    3^25236 < (2:ℕ)^39999 ∧
    19^10000 < (2:ℕ)^9500*12^6309*7^3691 ∧
    3^(151*24) < (2:ℕ)^(23*250) ∧
    5^500 < (2:ℕ)^683*3^302 ∧
    2^25 < (3:ℕ)^16 ∧ 12^64 < (4:ℕ)^25*7^64 ∧
    19^20 < (2:ℕ)^19*10^20 ∧
    2*966^20 > (1000:ℕ)^20 ∧ 16*101^20 > (19:ℕ)*100^20 := by decide +kernel

/-- La suma de todas las escalas bajas consume a lo sumo un tercio. -/
theorem escalas_bajas (R : ℝ) (hR : 19/10≤R) (k : ℕ) :
    3*(∑ j ∈ Finset.range (k+1), R^j) ≤ R^(k+3) := by
  have h0 : 0≤R := by linarith
  have hp : (19/10:ℝ)^2*(9/10) ≤ R^2*(R-1) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hR 2) (by linarith)
      (by norm_num) (by positivity)
  have hg : R^2+3≤R^3 := by nlinarith only [hp]
  induction k with
  | zero => simp; nlinarith [sq_nonneg R]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hm := mul_le_mul_of_nonneg_left hg (pow_nonneg h0 (k+1))
    calc
      3*((∑ j ∈ Finset.range (k+1), R^j)+R^(k+1)) ≤ R^(k+3)+3*R^(k+1) := by linarith
      _ ≤ R^(k+1+3) := by
        simp only [pow_succ] at hm ⊢
        linarith only [hm]

/-- Transporte de la cota al recurrir sólo a escalas menores. -/
theorem cerrar (F : ℕ → ℝ) (R : ℝ) (hR : 19/10≤R)
    (inicio : ∀ k<3, F k≤6*R^k)
    (paso : ∀ k, F (k+3)≤4*R^(k+3)+∑ j ∈ Finset.range (k+1), F j) :
    ∀ k, F k≤6*R^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k<3
    · exact inicio k h
    obtain ⟨l,rfl⟩ : ∃ l, k=l+3 := ⟨k-3,by omega⟩
    have hm : (∑ j ∈ Finset.range (l+1), F j) ≤ ∑ j ∈ Finset.range (l+1), 6*R^j :=
      Finset.sum_le_sum (fun j hj => ih j (by have := Finset.mem_range.mp hj; omega))
    rw [←Finset.mul_sum] at hm
    linarith [escalas_bajas R hR l,paso l]

theorem tiempo_lineal (k B : ℕ) (hB : 0<B) (hk : k/B+3 ≤ k) :
    k + B*(k-k/B-3) ≤ B*k := by
  have hm := Nat.mod_lt k hB
  have he := Nat.mod_add_div k B
  have hd : (k-k/B-3)+(k/B)+3=k := by omega
  have hx := congrArg (fun x : ℕ => B*x) hd
  simp only [Nat.mul_add] at hx
  nlinarith only [hm,he,hx,Nat.zero_le B]

end CompresionPorEscalas

#print axioms CompresionPorEscalas.etiqueta
#print axioms CompresionPorEscalas.maximo_dieciseis
#print axioms CompresionPorEscalas.banda
#print axioms CompresionPorEscalas.certificados
#print axioms CompresionPorEscalas.escalas_bajas
#print axioms CompresionPorEscalas.cerrar
#print axioms CompresionPorEscalas.tiempo_lineal
