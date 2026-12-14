/- La tolerancia decide cuántos cortes se agrupan. Al hacer crecer r
   desaparece el coste por corte en la escala de la masa armónica. -/
import AgruparHuecos
namespace Camaleonas.Huecos
open Salidas Finset Real
variable {n x b h r : ℕ} {c : ℕ → ℕ} {δ M : ℝ}

noncomputable def carga (x : ℕ) (c : ℕ → ℕ) (t : ℕ) := 1-pago x c t

theorem suma_carga (z n x : ℕ) (c : ℕ → ℕ) :
    suma z n (pago x c)=masa z n-suma z n (carga x c) := by
  simp [carga,suma,masa,sub_div,sum_sub_distrib]

theorem elegir (hδ : 0<δ) (M : ℝ) :
    ∃ r : ℕ, 0<r ∧ M≤δ*r := by
  obtain ⟨r,hr⟩ := exists_nat_gt (M/δ)
  refine ⟨r+1,by omega,?_⟩
  have := (div_lt_iff₀ hδ).mp hr
  push_cast; nlinarith

theorem armonico (hs : PrecioFijo) (hδ : 0<δ) (M : ℝ) :
    ∃ C : ℕ, ∀ {n x b h : ℕ} {c : ℕ → ℕ},
      0<x → x<2^b → 0<h → Admisible x n h c →
      (cortes n c:ℝ)≤M*masa (b+h) n →
      (1-δ)*masa (b+h) n ≤ suma (b+h) n (carga x c)+C := by
  have hd := half_pos hδ
  obtain ⟨r,hr,hm⟩ := elegir hd M
  obtain ⟨C,hf⟩ := hs r _ hd
  refine ⟨C+1,?_⟩
  intro n x b h c hx hb hh ha hc
  have he := cobro hf hr hd hx hb hh ha
  rw [suma_carga] at he
  have hv : ((cortes n c/r:ℕ):ℝ)*r≤cortes n c := by
    exact_mod_cast Nat.div_mul_le_self (cortes n c) r
  have hk : ((cortes n c/r:ℕ):ℝ) ≤ δ/2*masa (b+h) n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<r by positivity)
    rw [mul_right_comm (δ/2)]
    exact hv.trans (hc.trans (mul_le_mul_of_nonneg_right hm (masa_pos _ _)))
  push_cast; linarith

theorem lineal (hs : PrecioFijo) (r : ℕ) (hδ : 0<δ) :
    ∃ C : ℕ, ∀ {n x b h : ℕ} {c : ℕ → ℕ},
      0<x → x<2^b → 0<h → Admisible x n h c → cortes n c≤r →
      (1-δ)*n≤(b:ℝ)+C*h+∑ i ∈ range n, carga x c i := by
  obtain ⟨C,hf⟩ := hs r _ hδ
  refine ⟨C,?_⟩
  intro n x b h c hx hb hh ha hc
  have he := hf hx hb hh ha hc
  simp only [carga,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith

theorem carga_tope (x : ℕ) (c : ℕ → ℕ) (t : ℕ) :
    carga x c t ≤ if c t=0 then 1+beta else 0 := by
  unfold carga pago
  split
  · have ht : ((iterar t x%2:ℕ):ℝ)≤1 := by exact_mod_cast (show iterar t x%2≤1 by omega)
    nlinarith [beta_pos]
  · simp

theorem reciproco : (1+beta)*(Real.log 2/Real.log 3)=1 := by
  have h1 : Real.log 2≠0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have h2 : Real.log 3≠0 := (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  unfold beta; field_simp; ring

#check armonico
#print axioms armonico
#print axioms lineal
#print axioms carga_tope
#print axioms reciproco
end Camaleonas.Huecos
