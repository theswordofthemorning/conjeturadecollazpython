/- Reducción sin tabla de presupuestos. O el desplazamiento es
   cuadrático en s o el período admite un plazo de s/2 desacuerdos. -/
import ParejasUno
namespace Camaleonas
open Salidas TresUnos Real
variable {h n x s : ℕ}

theorem reducir_desplazamiento (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hp : 0<s) :
    min h (n-h)<anchoGiro n (s+1) s ∨
    n≤s*radioGiro n 2 s+anchoGiro n (s+1) s := by
  let A := anchoGiro n (s+1) s
  let D := radioGiro n 2 s
  have hr := hc.rotacion hh ht
  obtain ⟨u,k,hu,hu',huv⟩ := aproximar_giro hR hc.largo hc.positivo hr rfl hs (by decide : 2≤2)
  rw [show u=1 by omega] at huv
  obtain ⟨v,w,hv,hv',hwv⟩ := retorno_corto hR hc.largo hc.positivo hr rfl hs hp
  by_cases hl : n≤s*D+A
  · exact Or.inr hl
  have he : v*D+1*A<n := by have := Nat.mul_le_mul_right D hv'; omega
  have hw := reducir_error hwv (determinante_nulo huv hwv he) (by decide) hv
  unfold CercaMultiplo at hw
  rw [one_mul] at hw
  left
  by_cases hk : k=0
  · rw [hk,zero_mul] at hw
    omega
  have hn : n≤k*n := Nat.le_mul_of_pos_left n (by omega)
  omega

theorem log_por_distancia (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) :
    n.log2+1≤s := by
  have hu := periodo_distancia hR hc hp hh ht hs
  have hn := hc.largo
  have hb := Nat.log2_self_le (by omega : n≠0)
  by_contra! hw
  exact Nat.not_lt_of_le ((Nat.pow_le_pow_right (by decide) (by omega : s-15≤n.log2)).trans hb) hu

theorem distancias_variables (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) :
    min h (n-h)≤s^2 ∨ n≤s*plazoD (16*s) (s/2)+s^2 := by
  have hl := log_por_distancia hR hc hh ht hs hp
  have hd : siguienteAncho (s/2)≤s := by unfold siguienteAncho; omega
  have ha : anchoGiro n (s+1) s ≤ s^2 := by
    unfold anchoGiro
    have he : (s+1+1)/2+15≤s := by omega
    have hu := Nat.mul_le_mul_right s he
    rw [add_mul] at hu
    have hw := Nat.mul_le_mul_left ((s+1+1)/2) hd
    rw [pow_two]
    omega
  have hb : radioGiro n 2 s≤plazoD (16*s) (s/2) := by
    unfold radioGiro
    apply plazo_mono _ le_rfl
    simp only [anchoGiro,show (2+1)/2=1 by decide,one_mul]
    omega
  rcases reducir_desplazamiento hR hc hh ht hs (by omega) with h1|h2
  · exact Or.inl (h1.le.trans ha)
  exact Or.inr (h2.trans (Nat.add_le_add (Nat.mul_le_mul_left s hb) ha))

theorem plazo_geometrico (k b : ℕ) (hb : 12≤b) :
    (plazoD b k:ℝ)+2*b≤3*b*(5/3:ℝ)^k := by
  induction k generalizing b with
  | zero => rw [plazoD,pow_zero]; linarith
  | succ k ih =>
    have hl : 3*b≤2*siguienteAncho b := by unfold siguienteAncho; omega
    have hu : 3*siguienteAncho b≤5*b := by unfold siguienteAncho; omega
    have he := ih (siguienteAncho b) (by omega)
    have ht := mul_le_mul_of_nonneg_right (show 3*(siguienteAncho b:ℝ)≤5*b by exact_mod_cast hu)
      (show (0:ℝ)≤(5/3:ℝ)^k by positivity)
    rw [plazoD,Nat.cast_add,pow_succ]
    linarith only [show 3*(b:ℝ)≤2*siguienteAncho b by exact_mod_cast hl,he,ht]

#print axioms reducir_desplazamiento
#print axioms distancias_variables
#print axioms plazo_geometrico
end Camaleonas
