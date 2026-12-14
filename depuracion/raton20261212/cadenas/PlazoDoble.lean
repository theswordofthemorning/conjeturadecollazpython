/- La desigualdad de tres tramos se itera sobre prefijos solapados.
   La estimación aritmética se usa sólo hasta dimensión tres. -/
import UltimosCortes
import LimiteDoble
import PlazoExacto
namespace Camaleonas.Doble
open Salidas Real CadenaDeCortes

def margen (B K : ℕ) := 12*(B+2)+K.log2+17
variable {x y n B K p t s : ℕ}

theorem escala (hp : (p:ℝ)+margen B K≤2*margen B K*(7/5:ℝ)^s)
    (ht : (t:ℝ)+margen B K≤2*margen B K*(7/5:ℝ)^(s+2))
    (hn : 500*n ≤ 795*p+293*t+1001*B+500*(K.log2+17)) :
    (n:ℝ)+margen B K≤2*margen B K*(7/5:ℝ)^(s+3) := by
  have hw : 500*(n:ℝ) ≤ 795*p+293*t+1001*B+500*(K.log2+17:ℝ) := by exact_mod_cast hn
  have hv : 1001*(B:ℝ)+500*(K.log2+17:ℝ) ≤ 588*margen B K := by
    exact_mod_cast (show 1001*B+500*(K.log2+17)≤588*margen B K by unfold margen; omega)
  have hi : (0:ℝ)≤(margen B K:ℝ)*(7/5)^s := by positivity
  rw [pow_add] at ht ⊢
  linarith only [hp,ht,hw,hv,hi]

theorem plazo (he : Estimacion 3 60000 K) (hx : x<2^B) (hy : y<2^B)
    (hs : desacuerdos n x y=s) (hn : iterar n x≠iterar n y) :
    (n:ℝ)+margen B K≤2*margen B K*(7/5:ℝ)^s := by
  induction s using Nat.strongRecOn generalizing n with
  | ind s ih =>
    by_cases h : s≤2
    · have hb := Movil.plazo hx hy (hs.le.trans h) hn
      have ha : alfaGiro^2≤(2:ℝ)^2 := pow_le_pow_left₀ (by linarith [banda_alfa.1]) banda_alfa.2 _
      have hv := mul_le_mul_of_nonneg_left ha (show (0:ℝ)≤3*(B+2) by positivity)
      have hm : 12*((B:ℝ)+2)≤margen B K := by
        exact_mod_cast (show 12*(B+2)≤margen B K by unfold margen; omega)
      have hu := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤7/5) (n:=s))
        (show (0:ℝ)≤2*margen B K by positivity)
      linarith [Nat.cast_nonneg (α:=ℝ) B]
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 3≤s)
    rw [add_comm] at hr
    rw [hr] at hs ih ⊢
    obtain ⟨p,a,b,c,h0,h1,h2,h3⟩ := ultimos hs hn
    have hp := ih r (by omega) h1 (persiste hn (by omega))
    have ht := ih (r+2) (by omega) h2 (persiste hn (by omega))
    rw [h0]
    exact escala hp ht (h3.tiempos he hx hy)

theorem duracion (he : Estimacion 3 60000 K) (hx : x<2^B) (hy : y<2^B)
    (hs : desacuerdos n x y≤s) (hn : iterar n x≠iterar n y) :
    (n:ℝ)≤2*margen B K*(7/5:ℝ)^s := by
  have ht := plazo he hx hy rfl hn
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤7/5) hs)
    (show (0:ℝ)≤2*margen B K by positivity)
  exact (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) _)).trans (ht.trans hv)

#check plazo
#print axioms escala
#print axioms plazo
#print axioms duracion
end Camaleonas.Doble
