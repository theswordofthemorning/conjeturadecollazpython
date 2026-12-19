import UnionEnRuta
import BaileComun

/-!
  Control hasta la entrada bajo ℓ^30. El primer corte de ℓ pasos
  se puede rebasar hasta un margen relativo arbitrario de la fecha
  ln x / (ln 2 − (ln 3)/2).
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

open RelojesLibres

def Hasta (ε : ℝ) (x : ℕ) := ∀ i, Corto ε x i → EnCurso x (i+1)

theorem reservas (hp : Validado ε 1 0 1 0 x) : Hasta ε x := by
  have h : Reserva (holgura x) 1 0 x x := by simpa [Admitido] using hp.2.1
  intro i hi t ht
  have hu : t ≤ i := by omega
  have hv := hp.1.1 i hi
  have hc := abs_le.mp (h.camino hv t hu).1
  have hd := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu : (t:ℝ)≤ i)
    (show 0≤Power.drop by linarith only [drop_range.1])
  rw [←recorrido]
  by_contra! hh
  have hl := Ritmo.altura (positive h.positivo t) hh
  unfold Temprano at hv
  linarith only [hc,hd,hv,hl,h.margen,h.amplitud]

theorem alcanza (he : 0<ε) : Summable (costeQ (fun x => ¬Hasta ε x)) :=
  suma_subconjunto (fun _ h hp => h (reservas hp))
    (validos he (by decide : 0<1) (by decide : 0<1) 0 0)

def largo (x : ℕ) := 481*rango x/100

theorem fecha (hx : 0<x) : Corto (1/1000) x (largo x) := by
  have ht : 100*(largo x:ℝ) ≤ 481*rango x := by
    exact_mod_cast (Nat.mul_div_le (481*rango x) 100)
  have hl : (0.69314718:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hd : Power.drop ≤ 0.143842 := by
    unfold Power.drop
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
  unfold Corto
  linarith only [superior hx,ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (rango x)),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (largo x)),
    Nat.cast_nonneg (α:=ℝ) (rango x)]

def Recorrido (d x : ℕ) := Completo d x ∧ Ritmo.Bueno x ∧ EnCurso x (largo x+1)

theorem todas (hd : 0<d) : Summable (costeQ (fun x => ¬Recorrido d x)) := by
  refine suma_subconjunto ?_ (Fibras.serie_union (pocos hd) (Fibras.serie_union Ritmo.serie
    (alcanza (by norm_num : (0:ℝ)<1/1000))))
  intro x hu
  by_contra! h
  have hx := (not_not.mp h.2.1 : Ritmo.Bueno x)
  exact hu ⟨h.1,hx,h.2.2 _ (fecha hx.1)⟩

#print axioms reservas
#print axioms alcanza
#print axioms fecha
#print axioms todas
end
end Baile.Ruta
