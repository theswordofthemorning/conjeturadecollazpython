/- Interpolación entre escalas consecutivas con margen entero. -/
import EscalasExcursion
namespace TodoTecho
open Salidas TechoTerminal MinimosTecho PalabrasExcursion ExcursionFinita EscalasExcursion
variable {k n m L x y : Nat}

theorem larga {a b x y i j c K : Nat} (g : K≤k)
    (h : a^i<c^K*b^j) (p : 0<c) (q : 0<x) (v : c*x^i≤y^j) :
    (a*x^k)^i<(b*y^k)^j := by
  rw [Nat.mul_pow,Nat.mul_pow b,← Nat.pow_mul x,Nat.mul_comm k i,Nat.pow_mul,
      ← Nat.pow_mul y,Nat.mul_comm k j,Nat.pow_mul]
  have z := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p g))
  calc
    _ < (c^k*b^j)*(x^i)^k := Nat.mul_lt_mul_of_pos_right z (Nat.pow_pos (Nat.pow_pos q))
    _ = b^j*(c*x^i)^k := by rw [Nat.mul_pow c]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)

theorem siguiente (k : Nat) : N (k+1)=(192*2^126)*(2^126)^k := by
  unfold N
  rw [Nat.pow_succ',Nat.mul_assoc]

theorem margen (g : 2048≤k) : N (k+1)^28<M k^25 ∧ N (k+1)^16<B k^25 := by
  rw [siguiente]
  unfold M B
  exact ⟨larga (c:=4) g (by decide +kernel) (by decide) (by decide) (by decide +kernel),
         larga (c:=16) g (by decide +kernel) (by decide) (by decide) (by decide +kernel)⟩

theorem crece (k : Nat) : N k<N (k+1) := by
  have p := Nat.pow_pos (n:=k) (by decide : 0<2^126)
  rw [siguiente]
  exact Nat.mul_lt_mul_of_pos_right (by decide) p

attribute [local irreducible] N
theorem escala {K : Nat} (g : N K≤n) : ∃ k, K≤k ∧ N k≤n ∧ n<N (k+1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le g
  clear g
  induction u with
  | zero => exact ⟨K,Nat.le_refl _,Nat.le_refl _,crece _⟩
  | succ u ih =>
    obtain ⟨k,a,b,h⟩ := ih
    rw [← Nat.add_assoc]
    by_cases z : N K+u+1=N (k+1)
    · rw [z]
      exact ⟨k+1,by omega,Nat.le_refl _,crece _⟩
    exact ⟨k,a,by omega,by omega⟩

theorem ampliar {H : Nat} (p : Red L x y) (b : L≤H) : Red H x y := by
  induction p with
  | base g h => exact .base g (Nat.le_trans h b)
  | baja g h v => exact .baja g (Nat.le_trans h b) v
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

def Excursion (n m : Nat) := 1<m ∧ m≤n ∧ (∃ j, iterar j m<m) ∧
  (∀ j, iterar j m<m → ∃ i, i<j ∧ n^28<(iterar i m)^25) ∧
  (∀ L y, Red L m y → y<m → n^28<L^25)

theorem traslado (h : N k≤n) (p : n^28<M k^25)
    (u : BajaTras (M k) (N k) m) : Excursion n m := by
  obtain ⟨b,v,j,g⟩ := u
  refine ⟨v.1,Nat.le_trans b h,j,?_,?_⟩
  · intro l a
    obtain ⟨i,r,d⟩ := g l a
    exact ⟨i,r,Nat.lt_of_lt_of_le p (Nat.pow_le_pow_left (Nat.le_of_lt d) _)⟩
  intro l y r d
  have z : M k≤l := by
    by_cases e : l≤M k
    · have := v.2.2 _ (ampliar r e); omega
    omega
  exact Nat.lt_of_lt_of_le p (Nat.pow_le_pow_left z _)

theorem todo (g : N 2048≤n) :
    ∃ b, n^16<b^25 ∧ Muchos b (Excursion n) := by
  obtain ⟨k,a,h,v⟩ := escala g
  obtain ⟨u,w⟩ := margen a
  have z := Nat.le_of_lt v
  have y := (finitas (by omega : 100≤k)).2.2
  have d := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left z _) u
  refine ⟨B k,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left z _) w,?_⟩
  exact imagen (f:=id) y (fun _ q => traslado h d q.2) (fun _ _ _ _ e => e)

end TodoTecho
#print axioms TodoTecho.margen
#print axioms TodoTecho.escala
#print axioms TodoTecho.todo
