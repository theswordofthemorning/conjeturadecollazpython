import CodexBTricotomiaMargen

/- Codex B · Las bandas se pueden enunciar sólo con potencias naturales.
   Los enteros 1, 2, 16 y 17 proceden de comparaciones racionales exactas. -/
namespace CodexBCifrasMargen
open CodexBTricotomiaMargen CodexBMargenMinimo CodexBEscalaFechaPeso
open CodexBCasiEnClase Real Filter Topology
noncomputable section
variable {z x k : ℕ} {p : ℝ}

def corte (k : ℕ) := k*escala/log 10

theorem l10 : 0<log 10 := log_pos (by norm_num)

theorem limites :
    0<corte 1 ∧ corte 1<1/8 ∧ 1/5<corte 2 ∧ corte 16<2 ∧ 2<corte 17 := by
  have a := log_lt_log (show (0:ℝ)<(4/3)^8 by norm_num)
    (show (4/3:ℝ)^8<10 by norm_num)
  have b := log_lt_log (show (0:ℝ)<10 by norm_num)
    (show (10:ℝ)<(4/3)^10 by norm_num)
  have c := log_lt_log (show (0:ℝ)<10^2 by norm_num)
    (show (10:ℝ)^2<(4/3)^17 by norm_num)
  rw [log_pow] at a b
  rw [log_pow,log_pow] at c
  norm_num only [Nat.cast_ofNat] at a b c
  have g := CodexBEscalaFechaPeso.pos
  unfold corte escala at *
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [lt_div_iff₀ l10,div_lt_iff₀ l10,lt_div_iff₀ l10,div_lt_iff₀ l10,lt_div_iff₀ l10]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem orden (l : 0<x) (k m : ℕ) :
    10^m<x^k ↔ escala*m<corte k*log x := by
  have a : 0<(x:ℝ) := by exact_mod_cast l
  rw [corte,div_mul_eq_mul_div,lt_div_iff₀ l10]
  rw [←Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ←log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
  rw [mul_right_comm (k:ℝ) escala,mul_assoc escala,mul_comm ((k:ℝ)*log x) escala]
  exact (mul_lt_mul_iff_right₀ CodexBEscalaFechaPeso.pos).symm

theorem inverso (l : 0<x) (k m : ℕ) :
    x^k<10^m ↔ corte k*log x<escala*m := by
  have a : 0<(x:ℝ) := by exact_mod_cast l
  rw [corte,div_mul_eq_mul_div,div_lt_iff₀ l10]
  rw [←Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ←log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
  rw [mul_right_comm (k:ℝ) escala,mul_assoc escala,mul_comm ((k:ℝ)*log x) escala]
  exact (mul_lt_mul_iff_right₀ CodexBEscalaFechaPeso.pos).symm

theorem bajo (h : Tasa z p) (r : p<corte k) :
    Casi z (fun x=>10^minimo z x<x^k) := by
  apply (superior h r).desde
  filter_upwards [eventually_gt_atTop 0] with i l
  exact fun _ t=>(orden l _ _).mpr t

theorem sobre (h : Tasa z p) (r : corte k<p) :
    Casi z (fun x=>x^k<10^minimo z x) := by
  apply (inferior h r).desde
  filter_upwards [eventually_gt_atTop 0] with i l
  exact fun _ t=>(inverso l _ _).mpr t

end
end CodexBCifrasMargen
#print axioms CodexBCifrasMargen.limites
#print axioms CodexBCifrasMargen.orden
#print axioms CodexBCifrasMargen.bajo
#print axioms CodexBCifrasMargen.sobre
