import PagoComun
import AreaEmpate

/-!
  Fusión de las primeras dos partículas de una terna. El evento útil es
  cualquier par de partículas iguales. El plazo y los dos índices de
  origen pueden depender de la palabra binaria.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple Finset
noncomputable section
variable {x : ℝ} {p q r : Pt}

def distintas_tres (p q r : Pt) := p≠q ∧ q≠r ∧ r≠p

def costo (k : ℕ) (p q r : Pt) :=
  (∑ i ∈ range (2^k),
    if walk k i p ≠ walk k i q ∧ walk k i q ≠ walk k i r ∧ walk k i r ≠ walk k i p
    then (1:ℝ) else 0) / 2^k

def acumulada (n : ℕ) (p q r : Pt) := ∑ k ∈ range n, costo k p q r

def balance (n : ℕ) (x : ℝ) (p q r : Pt) := 4*acumulada n p q r - 6104*penal x p q r

theorem cuenta_pos {D : ℝ} (hD : 0≤D) (x : ℝ) (p q : Pt) : 0 ≤ cuentaPar D x p q := by
  unfold cuentaPar
  exact add_nonneg (mul_nonneg (by linarith) (fondo_pos primera _ _ _))
    (mul_nonneg (by linarith only [amplitud_pos,centro_pos]) (fondo_pos segunda _ _ _))

theorem penal_pos (x : ℝ) (p q r : Pt) : 0 ≤ penal x p q r := by
  have h := perimetro_pos p q r
  exact add_nonneg (add_nonneg (cuenta_pos h _ _ _) (cuenta_pos h _ _ _))
    (cuenta_pos h _ _ _)

theorem simetrica (D x : ℝ) (p q : Pt) : cuentaPar D x p q=cuentaPar D x q p := by
  unfold cuentaPar
  rw [fondo_sim _ _ _ p q,fondo_sim _ _ _ p q]

theorem giro (n : ℕ) (x : ℝ) (p q r : Pt) : balance n x p q r = balance n x q r p := by
  have he : perimetro p q r=perimetro q r p := by unfold perimetro; ring
  have ha : acumulada n p q r=acumulada n q r p := by
    unfold acumulada costo
    apply sum_congr rfl
    intro k _
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    exact propext and_rotate
  simp only [balance,ha,penal,he]
  ring

theorem cambio12 (n : ℕ) (x : ℝ) (p q r : Pt) :
    balance n x p q r = balance n x q p r := by
  have he : perimetro p q r=perimetro q p r := by
    unfold perimetro
    rw [gap_swap p q,gap_swap q r,gap_swap r p]
    ring
  have ha : acumulada n p q r=acumulada n q p r := by
    unfold acumulada costo
    apply sum_congr rfl
    intro k _
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    apply propext
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨a.symm,c.symm,b.symm⟩
    · rintro ⟨a,b,c⟩
      exact ⟨a.symm,c.symm,b.symm⟩
  simp only [balance,ha,penal,he]
  rw [simetrica _ _ p q,simetrica _ _ q r,simetrica _ _ r p]
  ring

theorem fusion {n : ℕ} (h : ¬distintas_tres p q r) : acumulada n p q r=0 := by
  unfold distintas_tres at h
  by_cases a : p=q
  · subst q
    simp [acumulada,costo]
  by_cases b : q=r
  · subst r
    simp [acumulada,costo]
  have e : r=p := by_contra fun c => h ⟨a,b,c⟩
  subst r
  simp [acumulada,costo]

theorem dos_continuaciones (k : ℕ) (p q r : Pt) :
    2*costo (k+1) p q r = costo k (adv 0 p) (adv 0 q) (adv 0 r) +
      costo k (adv 1 p) (adv 1 q) (adv 1 r) := by
  unfold costo
  rw [pow_succ' (2:ℕ),split_bits,pow_succ' (2:ℝ)]
  have h (i : ℕ) (v : Pt) : walk (k+1) (2*i) v = walk k i (adv 0 v) := by
    simpa using walk_low k i 0 (by decide) v
  simp only [h,walk_low k _ 1 (by decide)]
  ring_nf

theorem doble (n : ℕ) (h : distintas_tres p q r) :
    2*acumulada (n+1) p q r = 2 + acumulada n (adv 0 p) (adv 0 q) (adv 0 r) +
      acumulada n (adv 1 p) (adv 1 q) (adv 1 r) := by
  have hz : costo 0 p q r=1 := by simp [costo,walk,h.1,h.2.1,h.2.2]
  unfold acumulada
  rw [sum_range_succ',mul_add,mul_sum,sum_congr rfl (fun k _ => dos_continuaciones k p q r),
    sum_add_distrib,hz]
  ring

theorem cota_paso (n : ℕ) (hp : 0≤v x p) (hq : 0≤v x q) (hr : 0≤v x r)
    (h : distintas_tres p q r) :
    2*balance (n+1) x p q r + 12208*(perimetro p q r+1)*sumap 0.99 x p q r ≤
      8 + balance n (root x 0) (adv 0 p) (adv 0 q) (adv 0 r) +
      balance n (root x 1) (adv 1 p) (adv 1 q) (adv 1 r) := by
  have hb := penal_baja hp hq hr h.1 h.2.1 h.2.2
  unfold balance
  linarith only [doble n h,hb]

end
#print axioms giro
#print axioms cambio12
#print axioms fusion
#print axioms doble
#print axioms cota_paso
end TresPistas
