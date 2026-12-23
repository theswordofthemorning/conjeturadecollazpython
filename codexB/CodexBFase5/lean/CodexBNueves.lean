import CodexBHuecos
import CuentaTreinta

/- Codex B · Al afinar la resolución, los descensos fuertes
   simultáneos de todos los residuos ocupan una proporción que
   tiende a uno. Esta estimación no usa la conjetura de Collatz. -/
namespace CodexBNueves
open Salidas Reinicios Finset CuentaTreinta CodexBResiduoTrazo
variable {m t n r c x : ℕ}

def pesadas (m n : ℕ) :=
  ((muchos n) ×ˢ (range m)).image (fun p=> (p.1+32^n*p.2)/m)

def aparte (m n c : ℕ) := range (c*27^n) ∪ pesadas m n

theorem cuenta (m n c : ℕ) : #(aparte m n c)≤c*27^n+m*29^n := by
  unfold aparte pesadas
  refine (card_union_le _ _).trans ?_
  rw [card_range, mul_comm m]
  apply Nat.add_le_add_left
  apply card_image_le.trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (cuantos n)

theorem ubica (h : x<32^n*m) (g : 3*n<peso (5*n) x) : x/m∈pesadas m n := by
  have a : 0<32^n := by positivity
  have q : 2^(5*n)=32^n := by rw [pow_mul];rfl
  have z := alzar (5*n) (x%32^n) (x/32^n)
  rw [q,Nat.mod_add_div] at z
  refine mem_image.mpr ⟨(x%32^n,x/32^n),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ a),z.2 ▸ g⟩
  · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul a).mpr (by rw [mul_comm];exact h))
  exact congrArg (·/m) (Nat.mod_add_div x (32^n))

theorem pequeno (l : r<m) (f : t<32^n) (u : t∉pesadas m n) :
    peso (5*n) (r+m*t)≤3*n := by
  have a := Nat.mul_le_mul_left m (show t+1≤32^n from f)
  rw [Nat.mul_succ,mul_comm m (32^n)] at a
  by_contra! p
  have v := ubica (by omega : r+m*t<32^n*m) p
  rw [Nat.add_mul_div_left _ _ (by omega : 0<m),Nat.div_eq_of_lt l,zero_add] at v
  exact u v

theorem descenso (l : r<m) (f : t<32^n) (u : t∉aparte m n c) (v : 0<c) (j : ℕ) :
    c*iterar (5*n) (r+m*(t+32^n*j))<r+m*(t+32^n*j) := by
  rw [aparte,mem_union,mem_range,not_or,not_lt] at u
  have q : 2^(5*n)=32^n := by rw [pow_mul];rfl
  have a := Nat.mul_le_mul_left m (show t+1≤32^n from f)
  rw [Nat.mul_succ,mul_comm m (32^n)] at a
  have h := tamano (J:=5*n) (r:=r+m*t) (b:=m) (by rw [q];omega)
  have b : 3^peso (5*n) (r+m*t)≤27^n :=
    (Nat.pow_le_pow_right (by decide : 0<3) (pequeno l f u.2)).trans
      (by rw [pow_mul];rfl)
  have i := (Nat.mul_le_mul_left c b).trans u.1
  have e : c*iterar (5*n) (r+m*t)<r+m*t := calc
    _ < c*(3^peso (5*n) (r+m*t)*m) := Nat.mul_lt_mul_of_pos_left h v
    _ = m*(c*3^peso (5*n) (r+m*t)) := by ring
    _ ≤ m*t := Nat.mul_le_mul_left _ i
    _ ≤ _ := Nat.le_add_left _ _
  have z := (alzar (5*n) (r+m*t) (m*j)).1
  rw [q] at z
  rw [show r+m*(t+32^n*j)=r+m*t+32^n*(m*j) by ring,z,mul_add,←mul_assoc c _ (m*j)]
  exact Nat.add_lt_add_of_lt_of_le e (Nat.mul_le_mul_right _ (i.trans f.le))

end CodexBNueves

#print axioms CodexBNueves.cuenta
#print axioms CodexBNueves.descenso

