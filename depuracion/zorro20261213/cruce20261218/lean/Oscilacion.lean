import Anticipo
import SaldoPar

/-!
  El término constante del fondo no entra en la oscilación. Para el
  primer descuento, la oscilación restante se controla con la segunda
  escala. Se usarán valores absolutos porque se lee el mismo bit.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple
noncomputable section
variable {s t x : ℝ} {p q : Pt}

def tarifa : ℝ := 1000000000*2^trial
def centro : ℝ := 10000000000+tarifa*trial
def amplitud : ℝ := 10000000000+tarifa*(trial*2^trial)

theorem tarifa_pos : 0 ≤ tarifa :=
  mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)

theorem centro_pos : 0 ≤ centro :=
  add_nonneg (by norm_num) (mul_nonneg tarifa_pos (Nat.cast_nonneg _))

theorem amplitud_min : 10000000000 ≤ amplitud :=
  le_add_of_nonneg_right (mul_nonneg tarifa_pos
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)))

theorem amplitud_pos : 0 ≤ amplitud := le_trans (by norm_num) amplitud_min

theorem pago_pos (hs : 0 ≤ s) (x : ℝ) (p q : Pt) : 0 ≤ pago s x p q := by
  have := size_nonneg x p q
  unfold pago
  positivity

theorem pago_uno (hg : gap p q=0) (s x : ℝ) : 1 ≤ pago s x p q := by
  rw [pago,hg,pow_zero,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (size_nonneg _ _ _))

theorem pago_sim (s x : ℝ) (p q : Pt) : pago s x p q=pago s x q p := by
  simp only [pago,size,gap_swap p q,add_comm (Real.sqrt (v x p))]

theorem fondo_sim (s t x : ℝ) (p q : Pt) : fondo s t x p q=fondo s t x q p := by
  simp only [fondo,resguardo,tiempo,tam,size,bono,gap_swap p q,add_comm (Real.sqrt (v x p)),
    reloj_simetrico p q,anticipo_simetrico p q]

theorem descompone (s t x : ℝ) (p q : Pt) :
    fondo s t x p q - centro =
      tiempo s p q + tam s x p q -
      (10000000000*t^gap p q + tarifa*((trial:ℝ)-future p q)) := by
  have e : bono p q = tarifa*future p q := (mul_assoc _ _ _).symm
  rw [fondo,centro,resguardo,e,tope]
  ring

theorem oscilacion (h : Escala s t) (x : ℝ) (p q : Pt) :
    |fondo s t x p q-centro| ≤ amplitud*pago t x p q := by
  obtain ⟨hs,hst,ht,_,_⟩ := rango h
  have hh := pow_nonneg ht.le (gap p q)
  have hw := size_nonneg x p q
  have h1 : 0 ≤ tiempo s p q := by unfold tiempo; positivity
  have h2 : 0 ≤ tam s x p q := mul_nonneg (pow_nonneg hs.le _) hw
  have h3 := mul_nonneg tarifa_pos (sub_nonneg.mpr (future_le p q))
  have h4 := mul_le_mul_of_nonneg_left (cubierto h p q) tarifa_pos
  have h5 := mul_nonneg amplitud_pos (mul_nonneg hh hw)
  have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hst (gap p q)) hw
  rw [descompone,pago,abs_le]
  constructor
  · unfold amplitud at h5 ⊢
    linarith only [h1,h2,h4,h5]
  · have a := mul_le_mul_of_nonneg_right amplitud_min hh
    have b := mul_le_mul_of_nonneg_right amplitud_min (mul_nonneg hh hw)
    unfold tam
    linarith only [a,b,limita h p q,h6,hh,h3,mul_nonneg hh hw]

theorem pago_sigue (h : Escala s t) (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    pago s (root x 0) (adv 0 p) (adv 0 q) +
    pago s (root x 1) (adv 1 p) (adv 1 q) ≤ 4*pago s x p q := by
  have hs := pow_nonneg (rango h).1.le (gap p q)
  have hh := costo_tam h hp hq
  unfold tam at hh
  unfold pago
  linarith only [cruce_potencias h p q 0,cruce_potencias h p q 1,hh,
    hs,mul_nonneg hs (size_nonneg x p q)]

end
#print axioms fondo_sim
#print axioms oscilacion
#print axioms pago_sigue
end TresPistas
