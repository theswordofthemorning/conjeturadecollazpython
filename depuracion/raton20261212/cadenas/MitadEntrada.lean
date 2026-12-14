/- Un umbral racional legible. Si m≤2W y se reutiliza al menos
   la mitad del peso, F≥0,697 W−4. -/
import FrecuenciaEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {b n x : ℕ} {S : Finset Parte}

theorem log_41 : beta≤24/41 := by
  have hv : (3:ℝ)^41≤2^65 := by norm_num
  have ht := Real.log_le_log (by positivity) hv
  rw [Real.log_pow,Real.log_pow] at ht
  norm_num at ht
  have hu : Real.log 3/Real.log 2≤65/41 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  unfold beta; linarith

theorem log_50 : 29/50≤beta := by
  have hv : (2:ℝ)^79≤3^50 := by norm_num
  have ht := Real.log_le_log (by positivity) hv
  rw [Real.log_pow,Real.log_pow] at ht
  norm_num at ht
  have hu : 79/50≤Real.log 3/Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  unfold beta; linarith

theorem aritmetica {W F : ℝ} (hw : 0≤W) (hf :
    (2+beta)*W/8 ≤ 2*(1+beta-1/10)*((1+beta)*F-W+5)+(1/10)^2*W+2*(1+beta)*beta+2) :
    697/1000*W-4≤F := by
  by_contra! h
  have hp : 0<2*(1+beta-1/10)*(1+beta) := by nlinarith [beta_pos]
  have ht := mul_lt_mul_of_pos_left h hp
  have hu : 2*(1+beta-1/10)*((1+beta)*(697/1000)-1)+(1/10)^2 ≤ (2+beta)/8 := by
    nlinarith only [log_41,log_50,mul_nonneg (sub_nonneg.mpr log_41)
      (show 0≤beta+24/41 by linarith [beta_pos])]
  have hv : 2*(1+beta-1/10)*(5-4*(1+beta))+2*(1+beta)*beta+2≤0 := by
    nlinarith [log_50]
  linarith only [ht,hf,hv,mul_le_mul_of_nonneg_right hu hw]

theorem mitad (hb : 0<b) (hx : 0<x) (hx' : x<2^b) (hd : Distintos x n)
    (hl : Lectura x n S) (ha : Abierta x S) (hm : (S.card:ℝ)≤2*masa b n)
    (hr : masa b n≤2*∑ p ∈ S, solape b p) :
    697/1000*masa b n-4 ≤ impares x b n := by
  have hw := masa_pos b n
  by_cases hh : masa b n=0
  · have hi : 0 ≤ impares x b n :=
      sum_nonneg (fun t _ => mul_nonneg (Nat.cast_nonneg (iterar t x%2)) (w_pos hb t).le)
    linarith
  have ht : 0<masa b n := lt_of_le_of_ne hw (Ne.symm hh)
  apply aritmetica hw
  have hv := solo_pesos hb hx hx' hd hl ha (show (1:ℝ)/10≤1+beta by linarith [beta_pos])
  generalize he : 2*(1+beta-1/10)*((1+beta)*impares x b n-masa b n+5)+
    (1/10)^2*masa b n+2*(1+beta)*beta+2=L at hv ⊢
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hr 2)
    (show 0≤2+beta by linarith [beta_pos])
  have hn : 0≤L := by
    by_contra! h
    have ho : 0<2+beta := by linarith [beta_pos]
    have hh : 0<(2+beta)*(masa b n)^2 := by positivity
    linarith only [hh,hv,hp,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg S.card) h.le]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hp,hv,mul_le_mul_of_nonneg_right hm hn]

#check mitad
#print axioms log_41
#print axioms log_50
#print axioms aritmetica
#print axioms mitad
end Camaleonas.Entradas
