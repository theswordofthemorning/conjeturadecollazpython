import TresCostes

/-!
  Se separa el coste cuadrático de la parte que se recupera como
  descenso local. Las constantes sobre el segundo término pueden ser
  grandes, pero no modifican el coeficiente del primero.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}

def precio (x : ℝ) (p q r : Pt) :=
  6105*penal x p q r + suma (fondo 0.994 0.996 x) p q r

def deuda (x : ℝ) (p q r : Pt) :=
  (perimetro p q r+1)*sumap 0.99 x p q r+sumap 0.994 x p q r

def extra (x : ℝ) (p q r : Pt) := 4+deuda x p q r

def fijo := 6105*(6*amplitud+3*centro)+1
def alto := 6105*(3*(centro+8000)+100)+fijo*(3*(centro+8000)+100)+5000
def K := alto^2+alto+100

theorem uno (s x : ℝ) (hs : 0≤s) (p q r : Pt) : 0 ≤ sumap s x p q r :=
  add_nonneg (add_nonneg (pago_pos hs _ _ _) (pago_pos hs _ _ _)) (pago_pos hs _ _ _)

theorem precio_pos (x : ℝ) (p q r : Pt) : 0 ≤ precio x p q r :=
  add_nonneg (mul_nonneg (by norm_num) (penal_pos x p q r))
    (add_nonneg (add_nonneg (fondo_pos segunda _ _ _) (fondo_pos segunda _ _ _))
      (fondo_pos segunda _ _ _))

theorem deuda_pos (x : ℝ) (p q r : Pt) : 0 ≤ deuda x p q r :=
  add_nonneg (mul_nonneg (add_nonneg (perimetro_pos p q r) zero_le_one) (pago_total _ _ _ _))
    (uno _ _ (by norm_num) _ _ _)

theorem fijo_pos : 0 < fijo := by
  have := amplitud_pos
  have := centro_pos
  unfold fijo
  positivity

theorem alto_pos : 0 < alto := by
  have := fijo_pos
  have := centro_pos
  unfold alto
  positivity

theorem K_grande : 100 ≤ K := by
  unfold K
  linarith only [alto_pos,sq_nonneg alto]

theorem tope_fondo {s t : ℝ} (h : Escala s t) (x : ℝ) (p q : Pt) :
    fondo s t x p q ≤ centro+8000+100*pago s x p q := by
  obtain ⟨hs,_,ht,_,hu⟩ := rango h
  have ha := descompone s t x p q
  have hb := pow_nonneg ht.le (gap p q)
  have hc := mul_nonneg tarifa_pos (sub_nonneg.mpr (future_le p q))
  unfold tam at ha
  unfold pago
  linarith only [ha,limita h p q,hc,hb,pow_nonneg hs.le (gap p q)]

theorem tope_suma {s t : ℝ} (h : Escala s t) (x : ℝ) (p q r : Pt) :
    suma (fondo s t x) p q r ≤ 3*(centro+8000)+100*sumap s x p q r := by
  unfold suma sumap
  linarith only [tope_fondo h x p q,tope_fondo h x q r,tope_fondo h x r p]

theorem forma (x : ℝ) (p q r : Pt) :
    precio x p q r = 6105*(perimetro p q r+1)*suma (fondo 0.99 0.994 x) p q r+
      fijo*suma (fondo 0.994 0.996 x) p q r := by
  simp only [precio,penal,cuentaPar,suma,fijo]
  ring

theorem tope_precio (x : ℝ) (p q r : Pt) :
    precio x p q r + 5000*(perimetro p q r+1) ≤
      alto*(perimetro p q r+1+deuda x p q r) := by
  have hu := perimetro_pos p q r
  have hv := pago_total x p q r
  have hw := uno 0.994 x (by norm_num) p q r
  let C := 3*(centro+8000)+100
  have c : 100 ≤ C := by unfold C; linarith only [centro_pos]
  have C1 : (perimetro p q r + 1)*suma (fondo 0.99 0.994 x) p q r ≤
      C*(perimetro p q r+1+deuda x p q r) := by
    have h := mul_le_mul_of_nonneg_left (tope_suma primera x p q r)
      (add_nonneg hu zero_le_one)
    have hh := mul_le_mul_of_nonneg_right c (mul_nonneg (add_nonneg hu zero_le_one) hv)
    have hh' := mul_nonneg (le_trans (by norm_num) c) hw
    unfold deuda C at *
    linarith only [h,hh,hh',hu]
  have C2 : suma (fondo 0.994 0.996 x) p q r ≤
      C*(perimetro p q r+1+deuda x p q r) := by
    have h := mul_le_mul_of_nonneg_right c hw
    have hh := mul_nonneg (le_trans (by norm_num) c) hu
    have hh' := mul_nonneg (le_trans (by norm_num) c) (mul_nonneg (add_nonneg hu zero_le_one) hv)
    unfold deuda C at *
    linarith only [h,hh,hh',tope_suma segunda x p q r]
  have h := mul_le_mul_of_nonneg_left C2 fijo_pos.le
  rw [forma,alto]
  unfold C at h C1
  linarith only [C1,h,deuda_pos x p q r]

theorem tope_total (h : p.1 ≤ q.1) (i : q.1 ≤ r.1) (x : ℝ) :
    (area p q r:ℝ)+precio x p q r ≤ 150*S p q r+K*(1+deuda x p q r) := by
  have hd := mul_nonneg (sq_nonneg alto) (deuda_pos x p q r)
  unfold K
  linarith only [cuadratica h i,tope_precio x p q r,cuadrada p q r,
    sq_nonneg (alto-perimetro p q r),Spos p q r,hd,deuda_pos x p q r,sq_nonneg alto]

end
#print axioms precio_pos
#print axioms deuda_pos
#print axioms K_grande
#print axioms tope_fondo
#print axioms tope_precio
#print axioms tope_total
end Listas
