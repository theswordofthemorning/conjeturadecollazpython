/- Conservar el valor real de la unión, incluso si es cero. -/
import EscalaUnion
namespace Camaleonas.Uniones
open Real Salidas TresUnos
variable {n m g p H x i u v c N : ℕ} {δ M K : ℝ}

theorem elevar (hs : Suma (3^i*u) (2^m*v) c)
    (h0 : 0<N) (hi : i≤N) (hu : 0<u) (hv : 0<v) (hu' : u≤2^N) (hc' : c≤2^N)
    (he : 0<δ) (hp : Cota (δ/16) M) (hm : 0<M) (hk : 1≤K) (hm' : 6*M≤K) :
    (2:ℝ)^m ≤ K*u*↑(max 1 c)*(2:ℝ)^(δ*N) := by
  by_cases hc : c=0
  · have hs := hs
    rw [hc] at hs
    have hi : (2:ℝ)^m≤u := by exact_mod_cast resonancia hv hs
    have hl : (1:ℝ)≤2^(δ*N) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [hc,show max 1 0=1 by decide,Nat.cast_one,mul_one]
    exact hi.trans ((le_mul_of_one_le_left (by positivity) hk).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (by positivity)) hl))
  have ha := empuje hp hm (by positivity) hu hv (Nat.pos_of_ne_zero hc) hs
  have hb := perdida he (mayorante hs h0 hi hu' hc')
  push_cast at hb
  refine ha.trans ?_
  rw [show max 1 c=c by omega,show M*(6*u*c:ℝ)=(6*M)*u*c by ring]
  gcongr

theorem descontar (δ : ℝ) (N : ℕ) {A : ℝ} (h : (2:ℝ)^N≤A*2^(δ*N)) :
    (2:ℝ)^((1-δ)*N) ≤ A := by
  apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^(δ*N))
  rw [←Real.rpow_add (by norm_num),show (1-δ)*N+δ*N=(N:ℝ) by ring,Real.rpow_natCast]
  exact h

theorem potencia (hs : Suma (3^i*u) (2^m*v) c)
    (hN : N=n+m) (hi : i≤N) (hu : 0<u) (hv : 0<v)
    (he : 0<δ) (hp : Cota (δ/16) M) (hm : 0<M) (hk : 1≤K) (hm' : 6*M≤K) :
    (2:ℝ)^((1-δ)*N) ≤ K*↑(2^n*u:ℕ)*↑(max 1 c) := by
  let P := 2^n*u*max 1 c
  by_cases hx : 2^N≤P
  · calc
      _ ≤ (2:ℝ)^(N:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_of_le_one_left (by positivity) (by linarith))
      _ = (2:ℝ)^N := by rw [Real.rpow_natCast]
      _ ≤ (↑(2^n*u:ℕ):ℝ)*↑(max 1 c) := by exact_mod_cast hx
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hk
  have ht : 0<2^n*u := by positivity
  have h1 : 0<max 1 c := by omega
  have ha : u≤P := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^n)).trans
    (Nat.le_mul_of_pos_right _ h1)
  have hb : c≤P := (le_max_right 1 c).trans (Nat.le_mul_of_pos_left _ ht)
  have h0 : 0<N := by by_contra! h; rw [show N=0 by omega,pow_zero] at hx; omega
  have hh := elevar hs h0 hi hu hv (by omega) (by omega) he hp hm hk hm'
  apply descontar
  calc
    _ = (2:ℝ)^n*2^m := by rw [←pow_add,←hN]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ)≤2^n)).trans
      (le_of_eq (by push_cast; ring))

#print axioms elevar
#print axioms potencia
#print axioms descontar
end Camaleonas.Uniones
