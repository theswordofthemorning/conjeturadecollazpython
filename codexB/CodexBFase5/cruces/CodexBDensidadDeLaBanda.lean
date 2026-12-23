import CodexBFrecuenciaDePruebas

/- Codex B · Densidad natural exacta de la prueba con parada variable
   en cualquier progresión con altura inicial estricta. -/
namespace CodexBDensidadDeLaBanda
open Filter Topology
open Reinicios (peso)
open CodexBProlongaLaAltura (altas hereda)
open CodexBResiduoTrazo (modulo)
open CodexBMediaComun (media)
open CodexBFrecuenciaDePruebas (cerca ambos)
open CodexBCuentaDeLaBanda (entran)
open CodexBColaDeLaBanda (quedan cola juntos prueba lee cualquiera exacto)
open CodexBDecisionDeLaBanda (usa rechaza cuenta_rechaza acierta falla)
attribute [local irreducible] peso
variable {p q r j : ℕ}
set_option maxHeartbeats 1800000

theorem pequena (n p q : ℕ) (e : 0<q) :
    ((quedan n p q:ℝ)/2^n)^2≤(p:ℝ)/(2*q)*(15/16:ℝ)^n := by
  have w : 2*(q:ℝ)*4^n*(quedan n p q:ℝ)^2≤p*(15:ℝ)^n := by
    exact_mod_cast cola n p q
  have l : (16:ℝ)^n=4^n*4^n := by rw [←mul_pow];norm_num
  rw [div_pow,div_pow,←pow_mul,mul_comm n 2]
  rw [show (2:ℝ)^(2*n)=4^n by rw [pow_mul];norm_num,l]
  field_simp
  linarith only [w]

theorem van (p : ℕ) (e : 0<q) :
    Tendsto (fun n=>(quedan n p q:ℝ)/2^n) atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ=>(15/16:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (g.const_mul ((p:ℝ)/(2*q))).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  apply squeeze_zero (fun _=>by positivity) _ h
  intro n
  exact Real.le_sqrt_of_sq_le (pequena n p q e)

theorem vienen (p : ℕ) (e : 0<q) :
    Tendsto (fun n=>(entran n p q:ℝ)/2^n) atTop (𝓝 1) := by
  have t := (van p e).const_sub (1:ℝ)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with n
  have h : (entran n p q:ℝ)+quedan n p q=2^n := by exact_mod_cast juntos n p q
  field_simp
  linarith only [h]

theorem residuo :
    Tendsto (fun n : ℕ=>1/(2:ℝ)^n) atTop (𝓝 0) := by
  simp only [one_div,←inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem mas (p : ℕ) (e : 0<q) :
    Tendsto (fun n : ℕ=>(((2^n-1)*entran n p q:ℕ):ℝ)/2^(n+(n+5)))
        atTop (𝓝 (1/32)) := by
  have h := ((residuo.const_sub 1).mul (vienen p e)).div_const 32
  rw [sub_zero,mul_one] at h
  apply h.congr'
  filter_upwards with n
  rw [Nat.cast_mul,Nat.cast_sub (by exact Nat.one_le_two_pow),Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add]
  field_simp
  ring

theorem menos (p : ℕ) (e : 0<q) :
    Tendsto (fun n : ℕ=>(((2^(n+5)-(2^n+1))*entran n p q:ℕ):ℝ)/2^(n+(n+5)))
        atTop (𝓝 (1-1/32)) := by
  have h := ((residuo.const_add 1).div_const 32).const_sub 1
  have u := h.mul (vienen p e)
  rw [add_zero,mul_one] at u
  apply u.congr'
  filter_upwards with n
  have g : (2:ℕ)^n+1≤2^(n+5) := by
    rw [pow_add]
    have : 0<(2:ℕ)^n := by positivity
    omega
  rw [Nat.cast_mul,Nat.cast_sub g]
  push_cast
  simp only [pow_add]
  field_simp
  ring

theorem limite (r j h : ℕ) (g : altas j r) :
    Tendsto (media (fun t=>usa j (r+modulo j h*t))) atTop (𝓝 (1/32)) := by
  apply ambos
  · intro x v
    apply cerca (fun n=>exacto r j h n n)
      (L:=fun n=>2^(j+n+1)*(j+n+1)) _ (mas (3^peso j r) (by positivity : 0<(2:ℕ)^j)) v
    intro n i l
    have m : 0<modulo j h := by unfold modulo;positivity
    exact acierta (hereda g h i) (l.trans ((Nat.le_mul_of_pos_left i m).trans
      (Nat.le_add_left _ r)))
  intro x v
  apply cerca (fun n=>cualquiera (cuenta_rechaza n) r j h n)
    (L:=fun _=>0) _ (menos (3^peso j r) (by positivity : 0<(2:ℕ)^j)) v
  exact fun _ _ _=>falla

end CodexBDensidadDeLaBanda
#print axioms CodexBDensidadDeLaBanda.pequena
#print axioms CodexBDensidadDeLaBanda.vienen
#print axioms CodexBDensidadDeLaBanda.limite
