import CodexBIntervaloDeLosLogaritmos

/- Codex B · Dos aproximaciones simultáneas con el mismo factor,
   control del tamaño de éste y errores de signos opuestos. -/
namespace CodexBDosAproximaciones
open Real
open CodexBFormasSimultaneas (Funcion)
open CodexBPrimitivaComun (L pos integra)
open CodexBTresExtremos (f G grado forma izquierda derecha uno)
open CodexBIntervaloDeLosLogaritmos (pequena)
noncomputable section
def tasa (m : ℕ) (x : ℝ) := L (grado m)*G m x/x
def margen (m : ℕ) := (4:ℝ)/2^m
variable {m : ℕ} {x a b : ℝ} {F : Funcion}
set_option maxHeartbeats 1250000

theorem mcm (D : ℕ) : L D≤(4:ℝ)^D := by
  unfold L
  exact_mod_cast CodexBDenominadorComun.cota D

theorem tope (m : ℕ) : L (grado m)*G m (-1)≤(2:ℝ)^(90*m+6) := by
  rw [G,uno,show (9:ℝ)-(-1)=10 by norm_num,grado,pow_mul]
  calc
    _ ≤ 4^(1+5*(2*m))*(10*(25447851000^2)^m) :=
      mul_le_mul_of_nonneg_right (mcm _) (by positivity)
    _ = 40*(4^10*25447851000^2)^m := by
      rw [show 1+5*(2*m)=1+10*m by omega,pow_add,pow_mul,mul_pow]
      ring
    _ ≤ 2^6*((2:ℝ)^90)^m := mul_le_mul (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity) (by positivity)
    _ = _ := by rw [←pow_mul,pow_add,mul_comm]

theorem error (m : ℕ) (l : 8≤x) (h : x≤12) : |tasa m x|≤margen m := by
  have a : 0<x := by linarith
  have b : |9-x|≤x := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [tasa,G,abs_div,abs_mul,abs_of_pos a,abs_of_pos (pos _),abs_mul,abs_pow]
  calc
    _ ≤ 4^(grado m)*(x*(1/1500)^(2*m))/x := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mcm _) (mul_le_mul b (pow_le_pow_left₀ (abs_nonneg _) (pequena l h) _)
          (by positivity) a.le) (by positivity) (by positivity)) a.le
    _ = 4*(4^10*(1/1500)^2)^m := by
      rw [grado,show 1+5*(2*m)=1+10*m by omega,pow_add,pow_mul,pow_mul,mul_pow]
      field_simp
    _ ≤ 4*((1:ℝ)/2)^m := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
        (by norm_num)
    _ = margen m := by rw [margen,div_pow,one_pow,mul_one_div]

theorem medio (p : ∀ x, 0<x → HasDerivAt F (tasa m x) x)
    (l : 0<a) (h : a<b) :
    ∃ c ∈ Set.Ioo a b, tasa m c=(F b-F a)/(b-a) :=
  exists_hasDerivAt_eq_slope F (tasa m) h
    (fun x hx=>(p x (l.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx=>p x (l.trans hx.1))

theorem primera (p : ∀ x, 0<x → HasDerivAt F (tasa m x) x) :
    0<F 9-F 8 ∧ F 9-F 8≤margen m := by
  obtain ⟨c,⟨l,h⟩,e⟩ := medio p (by norm_num : (0:ℝ)<8) (by norm_num : (8:ℝ)<9)
  rw [show (9:ℝ)-8=1 by norm_num,div_one] at e
  rw [←e]
  exact ⟨div_pos (mul_pos (pos _) (izquierda m l h)) (by linarith),
    (le_abs_self _).trans (error m l.le (by linarith))⟩

theorem segunda (p : ∀ x, 0<x → HasDerivAt F (tasa m x) x) :
    -3*margen m≤F 12-F 9 ∧ F 12-F 9≤0 := by
  obtain ⟨c,⟨l,h⟩,e⟩ := medio p (by norm_num : (0:ℝ)<9) (by norm_num : (9:ℝ)<12)
  have q := (abs_le.mp (error m (by linarith : 8≤c) h.le)).1
  have v : tasa m c≤0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (pos _).le (derecha m l)) (by linarith)
  rw [e,show (12:ℝ)-9=3 by norm_num] at q v
  constructor <;> linarith only [q,v]

theorem aproxima (m : ℕ) :
    ∃ (A : ℝ) (s t : ℤ), 0≤A ∧ A≤2^(90*m+6) ∧
      0<A*(log 9-log 8)+s ∧ A*(log 9-log 8)+s≤margen m ∧
      -3*margen m≤A*(log 12-log 9)+t ∧ A*(log 12-log 9)+t≤0 := by
  obtain ⟨A,F,l,h,d,t⟩ := integra (forma m)
  obtain ⟨u,f⟩ := t 8 (.inl rfl)
  obtain ⟨v,g⟩ := t 9 (.inr (.inl rfl))
  obtain ⟨w,k⟩ := t 12 (.inr (.inr rfl))
  have a := primera (m:=m) d
  have b := segunda (m:=m) d
  rw [g,f] at a
  rw [k,g] at b
  refine ⟨A,v-u,w-v,l,h.trans (tope m),?_⟩
  push_cast
  constructor
  · linarith only [a.1]
  exact ⟨by linarith only [a.2],by linarith only [b.1],by linarith only [b.2]⟩

end
end CodexBDosAproximaciones
#print axioms CodexBDosAproximaciones.tope
#print axioms CodexBDosAproximaciones.error
#print axioms CodexBDosAproximaciones.aproxima
