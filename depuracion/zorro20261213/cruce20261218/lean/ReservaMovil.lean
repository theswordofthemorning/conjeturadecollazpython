import TodasAfines

/-! Margen simultáneo para dos coeficientes de h bits y un origen u.
  El control termina cuando cada trayectoria baja de 2^(120 h). -/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}

def margenH (h k : ℕ) := 2*limite h (k+1+h)
def E (h u : ℕ) := margenH h (rango u)

theorem cubre_coste (h u : ℕ) : 120*((h:ℝ)+1) ≤ E h u := by
  unfold E margenH limite
  linarith only [radio_pos h (rango u+1+h),Nat.cast_nonneg (α:=ℝ) h]

theorem log_dos (x h : ℕ) (hx : x≤2^h) : Real.log x ≤ (h:ℝ) := by
  rcases Nat.eq_zero_or_pos x with e|hp
  · rw [e,Nat.cast_zero,Real.log_zero]; positivity
  have he := Real.log_le_log (by positivity : (0:ℝ)<x) (Nat.cast_le.mpr hx)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))

def Exige (h u x : ℕ) := Passage (2^(120*h)) x (E h u)

theorem perfil (hu : cumple u) (ha : admite h u) (hc : coef h a b) :
    Exige h u (a*u+b) := by
  obtain ⟨h1,h2⟩ := hu h ha a b hc
  obtain ⟨hp,_,ht,_⟩ := alto ha hc
  obtain ⟨t,hi,hd⟩ := llega h1 h2 (by have := ha.1; omega) hp
  refine ⟨t,hi,fun i he => (hd i he).loosen ?_⟩
  exact mul_le_mul_of_nonneg_left (limite_mono le_rfl
    (Nat.log_lt_of_lt_pow hp.ne' ht).le) (by norm_num)

theorem reserva (hu : cumple u) (ha : admite h u) (hc : coef h a b) :
    Reserva (E h u) a b u (a*u+b) := by
  obtain ⟨hp,_,_,ht⟩ := alto ha hc
  obtain ⟨t,hz,hg⟩ := perfil hu ha hc
  have hb : (h:ℝ)+1 ≤ E h u := by
    linarith only [cubre_coste h u,Nat.cast_nonneg (α:=ℝ) h]
  refine ⟨ha.2.1,hc.1,rfl,⟨hp,t,?_,hg⟩,?_,?_,?_⟩
  · have hl := log_dos _ _ hz.le
    push_cast at hl
    linarith only [hl,cubre_coste h u,Nat.cast_nonneg (α:=ℝ) h]
  · have hl := log_dos _ _ (Nat.log_lt_of_lt_pow hp.ne' ht).le
    rw [Nat.cast_add,Nat.cast_one] at hl
    exact hl.trans hb
  · have hl : a+b+1 ≤ 2^(h+1) := by
      have := hc.2
      have ht : 0 < 2^h := by positivity
      rw [pow_succ]; omega
    have hh := log_dos _ _ hl
    push_cast at hh
    exact (Real.log_le_iff_le_exp (by positivity)).mp (hh.trans hb)
  linarith only [cubre_coste h u,Nat.cast_nonneg (α:=ℝ) h]

theorem aplica (hu : cumple u) (ha : admite h u) (hc : coef h a b)
    (hd : coef h c d) (hi : Temprano (E h u) u i) (hj : Temprano (E h u) u j)
    (he : advance (a*u+b) i=advance (c*u+d) j) :
    Iguales a (a*u+b) i c (c*u+d) j :=
  rigidez (reserva hu ha hc) (reserva hu ha hd) hi hj he

theorem aplicaC (hu : cumple u) (ha : admite h u) (hc : coef h a b)
    (hd : coef h c d) (hi : TempranoC (E h u) u i) (hj : TempranoC (E h u) u j)
    (he : collatz^[i] (a*u+b)=collatz^[j] (c*u+d)) :
    ∃ s t, Temprano (E h u) u s ∧ Temprano (E h u) u t ∧
      advance (a*u+b) s = advance (c*u+d) t ∧ Iguales a (a*u+b) s c (c*u+d) t ∧
      clock (a*u+b) s+j = clock (c*u+d) t+i :=
  simultaneas (reserva hu ha hc) (reserva hu ha hd) hi hj he

end
#print axioms cubre_coste
#print axioms perfil
#print axioms reserva
#print axioms aplica
#print axioms aplicaC
end Escalas
