import TernaMovil

/-! Una sola desigualdad sirve para empates y niveles estrictos. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}

def recobro (x : ℝ) (p q r : Pt) :=
  (perimetro p q r+1)*sumap 0.99 x p q r

theorem baja (hv : correctas x p q r) (hd : distintas_tres p q r) :
    precio (root x 0) (adv 0 p) (adv 0 q) (adv 0 r)+
    precio (root x 1) (adv 1 p) (adv 1 q) (adv 1 r) ≤
    2*(precio x p q r - 6104*recobro x p q r - deuda x p q r) := by
  have ha := penal_baja hv.1 hv.2.1 hv.2.2 hd.1 hd.2.1 hd.2.2
  have hb := fondo_baja segunda hv.1 hv.2.1 hd.1
  have hc := fondo_baja segunda hv.2.1 hv.2.2 hd.2.1
  have hl := fondo_baja segunda hv.2.2 hv.1 hd.2.2
  simp only [precio,suma,recobro,deuda,sumap] at *
  linarith only [ha,hb,hc,hl]

theorem hijos (ih : Cota n) (hk : K ≤ k) (h : p.1 ≤ q.1) (i : q.1 ≤ r.1)
    (hv : correctas x p q r) :
    cuenta k n (root x 0) (adv 0 p) (adv 0 q) (adv 0 r)+
    cuenta k n (root x 1) (adv 1 p) (adv 1 q) (adv 1 r) ≤
    2*peso k*((area p q r:ℝ)-4+6104*recobro x p q r) := by
  by_cases he : p.1=q.1 ∨ q.1=r.1
  · have hr : (gap p r:ℝ)+1 ≤ recobro x p q r := costo_empate he x
    refine (add_le_add (hijo ih hk h i he hv 0) (hijo ih hk h i he hv 1)).trans ?_
    rw [←mul_add,mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr,Nat.cast_nonneg (α:=ℝ) (gap p r)])
      (peso_pos k).le
  have h1 : p.1<q.1 := by omega
  have h2 : q.1<r.1 := by omega
  have hs (b : ℕ) : cuenta k n (root x b) (adv b p) (adv b q) (adv b r) ≤
      peso k*(area (adv b p) (adv b q) (adv b r):ℝ) :=
    ih (orden h1 b) (orden h2 b) ⟨adv_nn hv.1 b,adv_nn hv.2.1 b,adv_nn hv.2.2 b⟩ hk
  have hl : (area (adv 0 p) (adv 0 q) (adv 0 r):ℝ)+
      area (adv 1 p) (adv 1 q) (adv 1 r)+8 ≤ 2*(area p q r:ℝ) := by
    exact_mod_cast orden_estricto h1 h2
  have hr : 0 ≤ recobro x p q r :=
    mul_nonneg (add_nonneg (perimetro_pos _ _ _) zero_le_one) (pago_total _ _ _ _)
  refine (add_le_add (hs 0) (hs 1)).trans ?_
  rw [←mul_add,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl,hr]) (peso_pos k).le

theorem hijas4 (ht : 0<t) (p q r : Pt) :
    cuota t (adv 0 p) (adv 0 q) (adv 0 r) + cuota t (adv 1 p) (adv 1 q) (adv 1 r) ≤
      2*(0.025*(F p q r+6*S p q r+3)/t) := by
  unfold cuota
  rw [←add_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [cuarto_paso p q r]) ht.le

theorem desciende (ih : Cota n) (hk : K ≤ k) (h : p.1 ≤ q.1) (i : q.1 ≤ r.1)
    (hv : correctas x p q r) (hd : distintas_tres p q r) :
    ((k:ℝ)+↑(n+1:ℕ))*peso (k+(n+1))*costo (n+1) p q r ≤ peso (k+1)*
      (((k:ℝ)+1) + ((area p q r:ℝ)+precio x p q r - 4 - deuda x p q r) +
      0.025*(F p q r+6*S p q r+3)/((k:ℝ)+1)) := by
  have hu : K ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith only [hk]
  have hj := hijos ih hu h i hv
  unfold cuenta at hj
  rw [show k+1+n=k+(n+1) by omega,Nat.cast_succ,add_assoc,add_comm (1:ℝ)] at hj
  have ha := mul_le_mul_of_nonneg_left (baja hv hd) (peso_pos (k+1)).le
  have hb := mul_le_mul_of_nonneg_left
    (hijas4 (by positivity : 0<(k:ℝ)+1) p q r) (peso_pos (k+1)).le
  have ht := congrArg (fun z : ℝ => (((k:ℝ)+((n:ℝ)+1))*peso (k+(n+1)))*z)
    (dos_continuaciones n p q r)
  rw [Nat.cast_succ]
  linarith only [ha,hb,hj,ht]

end
#print axioms baja
#print axioms hijos
#print axioms hijas4
#print axioms desciende
end Listas
