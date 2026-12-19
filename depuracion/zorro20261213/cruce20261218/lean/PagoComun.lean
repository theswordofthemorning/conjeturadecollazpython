import Oscilacion

/-!
  Multiplicar por el perímetro de la terna requiere pagar además el
  producto de las variaciones. La primera escala se pondera con D+1.
  La segunda, con una constante. Los dos hijos son los mismos en todo.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple
noncomputable section

def perimetro (p q r : Pt) : ℝ := (gap p q:ℝ)+gap q r+gap r p

def cuentaPar (D x : ℝ) (p q : Pt) :=
  (D+1)*fondo 0.99 0.994 x p q + (6*amplitud+3*centro)*fondo 0.994 0.996 x p q

def penal (x : ℝ) (p q r : Pt) :=
  let D := perimetro p q r
  cuentaPar D x p q + cuentaPar D x q r + cuentaPar D x r p

def sumap (s x : ℝ) (p q r : Pt) :=
  pago s x p q + pago s x q r + pago s x r p

variable {x : ℝ} {p q r : Pt}

theorem perimetro_pos (p q r : Pt) : 0 ≤ perimetro p q r := by
  unfold perimetro
  positivity

theorem cambio (p q r : Pt) (b : ℕ) :
    |perimetro (adv b p) (adv b q) (adv b r)-perimetro p q r| ≤ 3 := by
  have h (u v : Pt) : (gap (adv b u) (adv b v):ℝ) ≤ (gap u v:ℝ)+1 ∧
      (gap u v:ℝ) ≤ (gap (adv b u) (adv b v):ℝ)+1 := by exact_mod_cast gap_step u v b
  unfold perimetro
  rw [abs_le]
  constructor <;> linarith only [h p q,h q r,h r p]

theorem desvio (x : ℝ) (p q : Pt) :
    (gap (adv 0 p) (adv 0 q):ℝ) + gap (adv 1 p) (adv 1 q) ≤
      2*(gap p q:ℝ)+2*pago 0.994 x p q := by
  rcases Nat.eq_zero_or_pos (gap p q) with h|h
  · have hg (b : ℕ) : (gap (adv b p) (adv b q):ℝ) ≤ 1 := by
      exact_mod_cast ((gap_step p q b).1.trans (show gap p q+1≤1 by omega))
    linarith only [hg 0,hg 1,pago_uno h 0.994 x,Nat.cast_nonneg (α:=ℝ) (gap p q)]
  have hu : gap (adv 0 p) (adv 0 q) + gap (adv 1 p) (adv 1 q) ≤ 2*gap p q := by
    rcases dos_hijos h with h'|h'|h' <;> omega
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (pago_pos (by norm_num) _ _ _)))
  exact_mod_cast hu

theorem perimetro_medio (x : ℝ) (p q r : Pt) :
    perimetro (adv 0 p) (adv 0 q) (adv 0 r) + perimetro (adv 1 p) (adv 1 q) (adv 1 r) ≤
      2*perimetro p q r + 2*sumap 0.994 x p q r := by
  unfold perimetro sumap
  linarith only [desvio x p q,desvio x q r,desvio x r p]

theorem cov {A B : ℝ} (h : |A-B| ≤ 3) (x : ℝ) (p q : Pt) :
    (A-B)*(fondo 0.99 0.994 x p q-centro) ≤ 3*(amplitud*pago 0.994 x p q) := by
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  exact mul_le_mul h (oscilacion primera x p q) (abs_nonneg _) (by norm_num)

theorem medio {D A B : ℝ} (hD : 0≤D) (hA : |A-D|≤3) (hB : |B-D|≤3)
    (hp : 0≤v x p) (hq : 0≤v x q) (hd : p≠q) :
    cuentaPar A (root x 0) (adv 0 p) (adv 0 q) +
    cuentaPar B (root x 1) (adv 1 p) (adv 1 q) +
    2*(D+1)*pago 0.99 x p q + 6*centro*pago 0.994 x p q ≤
      2*cuentaPar D x p q + (A+B-2*D)*centro := by
  have a := cov hA (root x 0) (adv 0 p) (adv 0 q)
  have b := cov hB (root x 1) (adv 1 p) (adv 1 q)
  have hu := mul_le_mul_of_nonneg_left (fondo_baja primera hp hq hd)
    (show 0≤D+1 by linarith)
  have hc := mul_le_mul_of_nonneg_left (fondo_baja segunda hp hq hd)
    (show 0≤6*amplitud+3*centro by linarith only [amplitud_pos,centro_pos])
  have hr := mul_le_mul_of_nonneg_left (pago_sigue segunda hp hq) amplitud_pos
  unfold cuentaPar
  linarith only [a,b,hu,hc,hr]

theorem penal_baja (hp : 0≤v x p) (hq : 0≤v x q) (hr : 0≤v x r)
    (hd : p≠q) (he : q≠r) (hf : r≠p) :
    penal (root x 0) (adv 0 p) (adv 0 q) (adv 0 r) +
    penal (root x 1) (adv 1 p) (adv 1 q) (adv 1 r) +
    2*(perimetro p q r+1)*sumap 0.99 x p q r ≤ 2*penal x p q r := by
  have hh := perimetro_pos p q r
  have h1 := cambio p q r 0
  have h2 := cambio p q r 1
  have a := medio hh h1 h2 hp hq hd
  have b := medio hh h1 h2 hq hr he
  have c := medio hh h1 h2 hr hp hf
  have u := mul_le_mul_of_nonneg_right (perimetro_medio x p q r) centro_pos
  unfold sumap at u
  unfold penal sumap
  linarith only [a,b,c,u]

end
#print axioms cambio
#print axioms desvio
#print axioms perimetro_medio
#print axioms medio
#print axioms penal_baja
end TresPistas
