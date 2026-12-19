import Comprime

/-!
  Todas las formas 3^a u+b para 0≤a≤n y 0≤b<2^n a la vez.
  Los primeros 256n bits se dedican al recorte de la lista.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}

def abanico (n : ℕ) : SetP := range (n+1) ×ˢ range (2^n)

theorem miembro : p ∈ abanico n ↔ p.1 ≤ n ∧ p.2 < 2^n := by
  rw [abanico,mem_product,mem_range,mem_range,Nat.lt_succ_iff]

theorem entrada (hn : 1≤n) : Altas (258*n) (256*n) (abanico n) 0 := by
  refine ⟨by simp [Valid,v],fun p hp => ?_⟩
  have := (miembro.mp hp).1
  omega

theorem inicio_masa (n : ℕ) : mass (abanico n) 0 ≤ 8^n := by
  calc
    _ ≤ ∑ _ ∈ abanico n, (2:ℝ)^n := by
      refine sum_le_sum fun p hp => ?_
      simp only [v,mul_zero,sub_zero]
      apply Real.sqrt_le_iff.mpr
      have h := (miembro.mp hp).2.le
      have hl : (p.2:ℝ) ≤ 2^n := by exact_mod_cast h
      exact ⟨by positivity,hl.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩
    _ = ((n:ℝ)+1)*2^n*2^n := by
      rw [sum_const,nsmul_eq_mul,abanico,card_product,card_range,card_range]
      push_cast
      rfl
    _ ≤ (2:ℝ)^n*2^n*2^n := by
      have hh : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n))
      gcongr
    _ = _ := by rw [←mul_pow,←mul_pow]; norm_num

theorem corta (n : ℕ) : 0.98^(256*n)*mass (abanico n) 0 ≤ (1/16)^n := by
  refine (mul_le_mul_of_nonneg_left (inicio_masa n) (by positivity :
    0 ≤ (0.98:ℝ)^(256*n))).trans ?_
  rw [pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

def cargo (N j : ℕ) (a : ℝ) := C*2^66*(N:ℝ)^7/((1+j)*a)

theorem no_neg (ha : 0 < a) (N j : ℕ) : 0 ≤ cargo N j a := by
  have := Cpos
  unfold cargo
  positivity

theorem union (hn : 1 ≤ (N:ℝ)) (he : Altas N 0 A x)
    (ha : 0<a) (hj : a^1000 ≤ (1:ℝ)+j) :
    mu 2 A j ≤ 1*pesada N A x+cargo N j a+cargo N j a*mass A x := by
  have h1 := masa_pos A x
  have h2 := no_neg ha N j
  rw [one_mul]
  by_cases h : A.card ≤ 2^22*N
  · have h3 := tres hn he.niveles he.valida ha.le hj
    have hc : (A.card:ℝ) ≤ 2^22*N := by exact_mod_cast h
    rw [pesada,ite_eq_left h,zero_add,←mul_one_add,cargo,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),mul_comm]
    refine h3.trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 3)
      (by have := Cpos; positivity : 0≤C*N^4*(1+mass A x))).trans_eq ?_
    ring
  exact (mu_le 2 A j).trans ((demasiadas he h).trans (by linarith [mul_nonneg h2 h1]))

def K2 := C*2^66*258^7*(2+50*2^21*258)

theorem K2pos : 0<K2 := by
  have := Cpos
  unfold K2
  positivity

theorem comprimidas (hn : 1≤n) (ha : 0<a) (hj : a^1000 ≤ (1:ℝ)+j) :
    mu 2 (abanico n) (256*n+j) ≤ (1/16)^n + K2*n^8/((1+j)*a) := by
  have he : (1:ℝ) ≤ 258*n := by exact_mod_cast (show 1≤258*n by omega)
  have h := recorta zero_le_one (no_neg ha (258*n) j)
    (fun h => union (by push_cast; exact he) h ha hj) (entrada hn)
  rw [one_mul,add_assoc] at h
  refine h.trans (add_le_add (corta n) ?_)
  have hi : (0.98:ℝ)^(256*n)*mass (abanico n) 0 ≤ 1 :=
    (corta n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [←mul_one_add]
  calc
    _ ≤ cargo (258*n) j a*((2+50*2^21*258)*n) := by
      refine mul_le_mul_of_nonneg_left ?_ (no_neg ha _ _)
      push_cast
      linarith only [hi,hv]
    _ = _ := by
      unfold cargo K2
      push_cast
      ring

end
#print axioms entrada
#print axioms inicio_masa
#print axioms corta
#print axioms union
#print axioms comprimidas
end Listas
