import EncuentroAlto

/-!
  Presupuesto común de dos relojes. Cubre el control de prefijos y las
  dos formas afines iniciales. Los parámetros E y el margen son reales.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}

structure Reserva (E : ℝ) (a b u x : ℕ) : Prop where
  positivo : 0<u
  pendiente : 0<a
  origen : x=a*u+b
  perfil : 0<x ∧ ∃ r, Real.log (advance x r) ≤ 30*E ∧ ∀ i ≤ r, Accurate x i E
  margen : Real.log (Ritmo.rango x) ≤ E
  espacio : (a:ℝ)+b+1 ≤ Real.exp E
  amplitud : 10 ≤ E

theorem bits (x : ℕ) : Real.log x ≤ (Ritmo.rango x:ℝ)+1 := by
  rcases Nat.eq_zero_or_pos x with e|hp
  · subst x; simp [Ritmo.rango]
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  have hl := Real.log_le_log (by positivity : (0:ℝ)<x) (Nat.cast_le.mpr hi.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_succ] at hl
  exact hl.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))

theorem bits_dobles (x : ℕ) : Real.log (Ritmo.rango x) ≤ Ritmo.error x := by
  refine (bits _).trans ?_
  unfold Ritmo.error Ritmo.margen Ritmo.limite
  linarith only [Ritmo.radio_pos (Ritmo.rango (Ritmo.rango x)) (Ritmo.rango x),
    Nat.cast_nonneg (α:=ℝ) (Ritmo.rango (Ritmo.rango x))]

theorem reserva_inicial (hu : 0<u) (ha : 0<a) (hor : x=a*u+b)
    (hp : Ritmo.Bueno x) (hm : Ritmo.error x ≤ E) (he : (a:ℝ)+b+10≤E) :
    Reserva E a b u x := by
  have hl := (bits_dobles x).trans hm
  obtain ⟨hx,r,hr,hg⟩ := hp
  have hf := (Ritmo.altura (positive hx r) hr).trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  exact ⟨hu,ha,hor,⟨hx,r,hf,fun i hi => (hg i hi).loosen hm⟩,hl,
    by linarith only [he,Real.add_one_le_exp E],
    by linarith only [he,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]⟩

theorem Reserva.amplia (h : Reserva E a b u x) {F : ℝ} (he : E≤F) :
    Reserva F a b u x := by
  obtain ⟨hx,r,hr,hg⟩ := h.perfil
  exact ⟨h.positivo,h.pendiente,h.origen,
    ⟨hx,r,hr.trans (by linarith),fun i hi => (hg i hi).loosen he⟩,
    h.margen.trans he,h.espacio.trans (Real.exp_le_exp.mpr he),h.amplitud.trans he⟩

theorem Reserva.compara (h : Reserva E a b u x) :
    Real.log u ≤ Real.log x ∧ Real.log x ≤ Real.log u+E := by
  have ha := h.pendiente
  have hu := h.positivo
  have hx := h.perfil.1
  have hl : u ≤ x := by rw [h.origen]; exact (Nat.le_mul_of_pos_left _ ha).trans (by omega)
  have hh : x ≤ u*(a+b) := by
    rw [h.origen,mul_add,mul_comm u a]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hu) _
  refine ⟨Real.log_le_log (by positivity) (Nat.cast_le.mpr hl),?_⟩
  have he := Real.log_le_log (by positivity : (0:ℝ)<x) (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_add] at he
  exact he.trans (add_le_add le_rfl ((Real.log_le_iff_le_exp (by positivity)).mpr
    (by linarith only [h.espacio])))

theorem Reserva.anchos (h : Reserva E a b u x) :
    1 ≤ Real.exp E ∧ (a:ℝ)+b+1 ≤ Real.exp E ∧ Real.log x ≤ 2*Real.exp E := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp_iff.mpr (by linarith only [h.amplitud])
  have h2 := h.espacio
  refine ⟨h1,h2,(bits x).trans ?_⟩
  have he : (Ritmo.rango x:ℝ) ≤ Real.exp E := by
    rcases Nat.eq_zero_or_pos (Ritmo.rango x) with h0|h0
    · rw [h0,Nat.cast_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mp h.margen
  linarith

theorem Reserva.camino (h : Reserva E a b u x) (hi : drop*i+50*E ≤ Real.log u) :
    ∀ t ≤ i, Accurate x t E := by
  obtain ⟨_,d',hu,ha⟩ := h.perfil
  have hl := abs_le.mp (ha d' le_rfl).1
  have hj : i ≤ d' := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_left _ (show 0 < drop by linarith only [drop_range.1])
    linarith only [hi,h.compara.1,hu,hl,h.amplitud]
  exact fun t ht => ha t (ht.trans hj)

def Temprano (E : ℝ) (u i : ℕ) : Prop := drop*i+50*E ≤ Real.log u

theorem Reserva.corto (h : Reserva E a b u x) (hi : Temprano E u i) :
    (i:ℝ)+1+b ≤ 16*Real.exp E := by
  have h1 := mul_le_mul_of_nonneg_right drop_range.1 (Nat.cast_nonneg (α:=ℝ) i)
  unfold Temprano at hi
  linarith only [hi,h.compara.1,h.anchos.1,h.anchos.2.1,h.anchos.2.2,h1,h.amplitud,
    Nat.cast_nonneg (α:=ℝ) a]

theorem Reserva.alto (h : Reserva E a b u x) (hi : Temprano E u i) :
    ∀ t ≤ i, 2*Real.exp (25*E)*((i:ℝ)+1+b)+1 ≤ advance x t := by
  intro t ht
  have hc := abs_le.mp (h.camino hi t ht).1
  have hd := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
    (show 0≤drop by linarith only [drop_range.1])
  have hl : 49*E ≤ Real.log (advance x t) := by
    unfold Temprano at hi
    linarith only [hi,hd,hc,h.compara.1]
  have he : (1:ℝ) ≤ Real.exp (26*E) := Real.one_le_exp_iff.mpr (by linarith only [h.amplitud])
  have hs : (33:ℝ) ≤ Real.exp (23*E) := by
    linarith only [Real.add_one_le_exp (23*E),h.amplitud]
  calc
    _ ≤ 2*Real.exp (25*E)*(16*Real.exp E)+1 := by gcongr; exact h.corto hi
    _ = 32*Real.exp (26*E)+1 := by
      rw [show 26*E=25*E+E by ring, Real.exp_add]; ring
    _ ≤ 33*Real.exp (26*E) := by linarith
    _ ≤ Real.exp (49*E) := by
      rw [show 49*E=23*E+26*E by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ ≤ _ := (Real.le_log_iff_exp_le (by exact_mod_cast positive h.perfil.1 t :
      (0:ℝ)<advance x t)).mp hl

#print axioms bits
#print axioms bits_dobles
#print axioms reserva_inicial
#print axioms Reserva.amplia
#print axioms Reserva.compara
#print axioms Reserva.anchos
#print axioms Reserva.camino
#print axioms Reserva.corto
#print axioms Reserva.alto
end RelojesLibres
