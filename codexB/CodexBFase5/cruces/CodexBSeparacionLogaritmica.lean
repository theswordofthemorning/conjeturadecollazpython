import CodexBDosAproximaciones

/- Codex B · Para exponentes grandes basta una separación
   exponencial débil. No se usa ninguna cota externa para las
   formas lineales en logaritmos. -/
namespace CodexBSeparacionLogaritmica
open Real
open CodexBDosAproximaciones (aproxima margen)
variable {a b m : ℕ}
set_option maxHeartbeats 1650000

theorem transforma (a b : ℕ) :
    (2*(a:ℝ)-3*b)*(log 12-log 9)-(2*b-a)*(log 9-log 8)=a*log 2-b*log 3 := by
  rw [show (12:ℝ)=2^2*3 by norm_num,show (9:ℝ)=3^2 by norm_num,
    show (8:ℝ)=2^3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow]
  push_cast
  ring

theorem levanta {u v : ℤ} {A B x y M : ℝ}
    (w : 0≤x) (t : 0<y)
    (g : 0<x*y+A*u-B*v+4*M*margen m)
    (f : x*y+A*u-B*v<0)
    (z : ∃ k : ℤ, A*u-B*v=k)
    (c : 4*M*margen m≤1/2) : 1/2≤x*y := by
  obtain ⟨k,r⟩ := z
  have e := mul_nonneg w t.le
  have s : (k:ℝ)<0 := by linarith only [f,e,r]
  have d : (k:ℝ)≤-1 := by
    have : k<0 := by exact_mod_cast s
    exact_mod_cast (show k≤-1 by omega)
  linarith only [r,c,g,d]

theorem separa (u : 3*b<2*a) (v : a<2*b) (e : 0<(a:ℝ)*log 2-b*log 3)
    (t : 32*b≤2^m) : 1≤(2:ℝ)^(90*m+7)*(a*log 2-b*log 3) := by
  let U : ℝ := 2*(a:ℝ)-3*b
  let V : ℝ := 2*(b:ℝ)-a
  have r : 0<U := sub_pos.mpr (by exact_mod_cast u)
  have s : 0<V := sub_pos.mpr (by exact_mod_cast v)
  have j : U≤b := by unfold U;linarith only [show (a:ℝ)<2*b by exact_mod_cast v]
  obtain ⟨X,i,o,h,H,p,q,c,f⟩ := aproxima m
  have W := mul_nonpos_of_nonneg_of_nonpos r.le f
  have G := mul_pos s p
  let δ := (a:ℝ)*log 2-b*log 3
  have d : X*δ+U*o-V*i=U*(X*(log 12-log 9)+o)-V*(X*(log 9-log 8)+i) := by
    unfold δ U V
    rw [←transforma];ring
  have E : 4*(b:ℝ)*margen m≤1/2 := by
    rw [margen,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    linarith only [show 32*(b:ℝ)≤2^m by exact_mod_cast t]
  have R : 0≤margen m := by unfold margen;positivity
  have L : -3*(b:ℝ)*margen m ≤ U*(X*(log 12-log 9)+o) := by
    have := mul_le_mul_of_nonneg_left c r.le
    linarith only [this,mul_le_mul_of_nonneg_right j R]
  have B : V*(X*(log 9-log 8)+i)<(b:ℝ)*margen m := by
    have J : V<b := sub_lt_iff_lt_add.mpr (by
      have : (b:ℝ)<a := by exact_mod_cast (show b<a by omega)
      linarith)
    exact (mul_le_mul_of_nonneg_left q s.le).trans_lt
      (mul_lt_mul_of_pos_right J (by unfold margen;positivity))
  have C : 1/2≤X*δ := by
    refine levanta (u:=o) (v:= i) (A:=U) (B:=V) h e ?_ ?_ ?_ E
    · linarith only [L,B,d]
    · linarith only [W,G,d]
    exact ⟨(2*(a:ℤ)-3*b)*o-(2*(b:ℤ)-a)*i,by unfold U V;push_cast;rfl⟩
  have T := C.trans (mul_le_mul_of_nonneg_right H e.le)
  rw [show 90*m+7=90*m+6+1 by omega,pow_succ]
  unfold δ at T
  linarith only [T]

theorem escala (w : 32≤m) : 32*(128*(m+1))≤2^m := by
  induction m, w using Nat.le_induction with
  | base => decide
  | succ m l t => rw [pow_succ];omega

theorem grande (h : 4096≤b) (t : 3*b<2*a) (l : a<2*b)
    (e : 0<(a:ℝ)*log 2-b*log 3) : 1≤(2:ℝ)^(b-1)*(a*log 2-b*log 3) := by
  have r := escala (m:=b/128) (by omega)
  exact (separa (m:=b/128) t l e (by omega)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) e.le)

end CodexBSeparacionLogaritmica
#print axioms CodexBSeparacionLogaritmica.transforma
#print axioms CodexBSeparacionLogaritmica.separa
#print axioms CodexBSeparacionLogaritmica.grande
