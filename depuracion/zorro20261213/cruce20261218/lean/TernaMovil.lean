import Interes

/-! El lado izquierdo del presupuesto de una terna es simétrico. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}

def cuenta (k n : ℕ) (x : ℝ) (p q r : Pt) :=
  ((k:ℝ)+n)*peso (k+n)*costo n p q r - peso k*((k:ℝ)+precio x p q r+cuota k p q r)

def Cota (n : ℕ) := ∀ {p q r : Pt} {x : ℝ} {k : ℕ}, p.1 ≤ q.1 → q.1 ≤ r.1 →
    correctas x p q r → K ≤ k → cuenta k n x p q r ≤ peso k*(area p q r:ℝ)

theorem gira (k n : ℕ) (x : ℝ) (p q r : Pt) : cuenta k n x p q r=cuenta k n x q r p := by
  have he : perimetro p q r=perimetro q r p := by unfold perimetro; ring
  have ha : costo n p q r=costo n q r p := by
    unfold costo
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    exact propext and_rotate
  simp only [cuenta,ha,precio,cuota,F,suma,penal,he]
  ring

theorem cambia (k n : ℕ) (x : ℝ) (p q r : Pt) : cuenta k n x p q r=cuenta k n x q p r := by
  have he : perimetro p q r=perimetro q p r := by
    unfold perimetro
    rw [gap_swap p q,gap_swap q r,gap_swap r p]
    ring
  have ha : costo n p q r=costo n q p r := by
    unfold costo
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
  simp only [cuenta,ha,precio,cuota,F,suma,penal,he]
  rw [simetrica _ _ p q,simetrica _ _ q r,simetrica _ _ r p,
    fondo_sim _ _ _ p q,fondo_sim _ _ _ q r,fondo_sim _ _ _ r p,
    gap_swap p q,gap_swap q r,gap_swap r p]
  ring

theorem ordenar {P : Pt → Pt → Pt → Prop}
    (g : ∀ {a b c}, P a b c → P b c a) (s : ∀ {a b c}, P a b c → P b a c)
    (h : P p q r) (k n : ℕ) (x : ℝ) :
    ∃ a b c : Pt, a.1 ≤ b.1 ∧ b.1 ≤ c.1 ∧ P a b c ∧
      cuenta k n x p q r = cuenta k n x a b c := by
  let Q (a b c : Pt) := P a b c ∧ cuenta k n x p q r = cuenta k n x a b c
  have g' : ∀ {a b c}, Q a b c → Q b c a := fun h => ⟨g h.1,h.2.trans (gira ..)⟩
  have s' : ∀ {a b c}, Q a b c → Q b a c := fun h => ⟨s h.1,h.2.trans (cambia ..)⟩
  obtain ⟨a,b,c,u,v,hh,_⟩ := ordena (P:=Q) g' s' (p:=p) (q:=q) (r:=r) ⟨h,rfl⟩ 0 x
  exact ⟨a,b,c,u,v,hh⟩

theorem hijo (ih : Cota n) (hk : K≤k) (h : p.1≤q.1) (i : q.1≤r.1)
    (he : p.1=q.1 ∨ q.1=r.1) (hv : correctas x p q r) (b : ℕ) :
    cuenta k n (root x b) (adv b p) (adv b q) (adv b r) ≤
      peso k*((area p q r:ℝ)+6100*((gap p r:ℝ)+1)) := by
  have a := empate_sigue h i he hv b
  obtain ⟨u,v,w,hu,hv',⟨hc,u1,v1,w1,d⟩,e⟩ :=
    ordenar (P:=empate_hijo (root x b) p.1 (r.1+1)) (fun h => gira_hijo h)
      (fun h => cambia_hijo h) a k n (root x b)
  rw [e]
  refine (ih hu hv' hc hk).trans (mul_le_mul_of_nonneg_left ?_ (peso_pos _).le)
  have hs : gap u w ≤ gap p r+1 := by
    unfold limites at u1 w1
    unfold gap Nat.dist
    omega
  have hl : gap u v ≤ 1 ∨ gap v w ≤ 1 := by
    rw [gap_swap w u,adicion hu hv'] at d
    omega
  exact_mod_cast salto h i he hu hv' hs hl

end
#print axioms gira
#print axioms cambia
#print axioms ordenar
#print axioms hijo
end Listas
