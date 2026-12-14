/- El coste de ABC que lleva ε se acota antes de usarlo.
   Basta el caso x<2^N. Los exponentes intermedios son deliberadamente holgados. -/
import EnlaceUnion
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro
variable {n m g p H x i u v c N : ℕ}

theorem escala_tres (hp : p≤g) : escala g p≤3^g := by
  have ht := Nat.mul_le_mul_right (3^p) (Nat.pow_le_pow_left (by decide : 2≤3) (g-p))
  rw [←pow_add,Nat.sub_add_cancel hp] at ht
  exact ht

theorem mayorante (hs : Suma (3^i*u) (2^m*v) c)
    (h0 : 0<N) (hi : i≤N) (hu : u≤2^N) (hc : c≤2^N) :
    6*u*v*c≤(2^N)^16 := by
  let T := 2^N
  have h2 : 2≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤N from h0)
  have h3 : 3^i≤T^2 := by
    unfold T
    rw [←pow_mul,mul_comm N,pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<3) hi).trans (Nat.pow_le_pow_left (by decide) _)
  have hv : v≤T^4 := by
    have ht : 2^m*v≤3^i*u+c := by unfold Suma at hs; omega
    have ht' := (Nat.le_mul_of_pos_left v (by positivity : 0<2^m)).trans ht
    have hw : 3^i*u≤T^3 := (Nat.mul_le_mul h3 hu).trans (by rw [pow_succ T 2])
    have hh := hc.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) T)
    rw [pow_succ' T 3]
    exact le_trans (show v≤2*T^3 by omega) (Nat.mul_le_mul_right _ h2)
  have ht : 6≤T^3 := (by decide : 6≤2^3).trans (Nat.pow_le_pow_left h2 _)
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht hu) hv) hc).trans ?_
  change T^3*T*T^4*T≤T^16
  rw [←pow_succ,←pow_add,←pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem perdida {δ : ℝ} (he : 0<δ) (hc : c≤(2^N)^16) :
    (c:ℝ)^(δ/16)≤(2:ℝ)^(δ*N) := by
  have hv : (c:ℝ)≤((2:ℝ)^N)^16 := by exact_mod_cast hc
  refine (Real.rpow_le_rpow (by positivity) hv (by positivity)).trans ?_
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast_mul (by norm_num)]
  norm_num
  exact le_of_eq (by ring)

#print axioms escala_tres
#print axioms mayorante
#print axioms perdida
end Camaleonas.Uniones
