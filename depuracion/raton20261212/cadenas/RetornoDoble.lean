/- Si algún múltiplo t < 2a cierra el giro, los primeros a inicios
   dejan ventanas disjuntas de longitud al menos ⌊n/t⌋. -/
import VentanasDobles
namespace Camaleonas.Doble
open Salidas Real CadenaDeCortes
variable {n h a t x s K : ℕ}

theorem separacion (hn : 0<n) (ht : 0<t) (hd : n∣t*h)
    (ho : ∀ u, 0<u → u<a → ¬ n∣u*h) : Separados n h a (n/t) := by
  refine ⟨Nat.div_le_self ..,?_⟩
  intro u hu hv
  let v := u*h%n
  have hm : n∣t*v := by
    apply Nat.dvd_of_mod_eq_zero
    unfold v
    rw [Nat.mul_mod_mod,mul_left_comm]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd u)
  have hl : n∣t*(n-v) := by
    rw [Nat.mul_sub]
    exact Nat.dvd_sub (dvd_mul_left n t) hm
  have aux (z : ℕ) (hz : 0<z) (hp : n∣t*z) : n/t≤z :=
    Nat.le_of_mul_le_mul_left
      ((Nat.mul_div_le n t).trans (Nat.le_of_dvd (Nat.mul_pos ht hz) hp)) ht
  have hi := aux v (Nat.pos_of_ne_zero (fun h0 => ho u hu hv (Nat.dvd_of_mod_eq_zero h0))) hm
  have hu' : v<n := Nat.mod_lt _ hn
  have hw := aux (n-v) (by omega) hl
  exact ⟨hi,show v+n/t≤n by omega⟩

theorem acotar_margen (hp : 0<s) (a K : ℕ) :
    margen ((15+a)*s) K ≤ margen (15+a) K*s := by
  have hl := Nat.le_mul_of_pos_right (K.log2+41) hp
  unfold margen
  nlinarith only [hl]

def coste (a K : ℕ) := 2*a*(2*margen (15+a) K+1)

theorem corto (he : Estimacion 3 60000 K) (hR : CotaRhin)
    (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) (ha : 2≤a)
    (ho : ∀ u, 0<u → u<a → ¬ n∣u*h)
    (ht : 0<t) (ht' : t<2*a) (hd : n∣t*h) :
    (n:ℝ)≤(coste a K:ℝ)*s*(7/5:ℝ)^(s/a) := by
  have hn := hc.largo
  have hw := ventanas he hR hc hh hu hs hp (by omega) (separacion (by omega) ht hd ho)
  have hm : (margen ((15+a)*s) K:ℝ) ≤ (margen (15+a) K:ℝ)*s := by
    exact_mod_cast acotar_margen (show 0<s by omega) a K
  have hb : (1:ℝ)≤s := by exact_mod_cast (show 1≤s by omega)
  have hv := one_le_pow₀ (by norm_num : (1:ℝ)≤7/5) (n:=s/a)
  have hf : (↑(n/t):ℝ)+1 ≤ (2*(margen (15+a) K:ℝ)+1)*s*(7/5:ℝ)^(s/a) := by
    have hi := mul_le_mul_of_nonneg_right hm (zero_le_one.trans hv)
    have hz := one_le_mul_of_one_le_of_one_le hb hv
    linarith only [hw,hi,hz]
  have hl : (n:ℝ)≤2*a*(↑(n/t)+1:ℝ) := by
    have h1 := Nat.mod_lt n ht
    have h2 := Nat.div_add_mod n t
    have h3 := Nat.mul_le_mul_right (n/t+1) ht'.le
    rw [Nat.mul_succ] at h3
    exact_mod_cast (show n≤2*a*(n/t+1) by omega)
  refine hl.trans ((mul_le_mul_of_nonneg_left hf (show (0:ℝ)≤2*a by positivity)).trans ?_)
  unfold coste
  push_cast
  exact le_of_eq (by ring)

#print axioms separacion
#print axioms corto
end Camaleonas.Doble
