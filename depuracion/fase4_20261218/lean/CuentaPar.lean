import CancelacionPar
/- Cota cuadrática de una sola escala con origen, longitud y multiplicadores
   finitos. No intervienen hipótesis probabilísticas. -/
namespace CuentaPar
open Finset CancelacionPar

theorem completa {g d : ℕ} (p : 0<g) (b : d≤g) (x : ℕ) :
    ∑ i ∈ range g, pulso g d (i+x)^2 = (d:ℤ) := by
  rw [trasladar g x (fun i => pulso g d i ^ 2) (by
    intro i
    rw [cambio p b,neg_sq])]
  have h : (range g).filter (fun i => i<d) = range d := by
    ext i
    simp
    omega
  rw [←card_range d,←h,←sum_boole]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h1:=Nat.mod_eq_of_lt hi
  have h2:=Nat.mod_eq_of_lt (by omega : i<g*2)
  unfold pulso marca
  by_cases h3 : i<d <;> simp [h,h1,h2,h3]

theorem media {g d a b M : ℕ} (p : 0<g) (h : d≤g) (v : g*2 ∣ M)
    (pot : ∃ n, g=2^n) :
    ∑ z ∈ range M, ∑ c ∈ range g, producto g d a b z c =
      (if b%(g*2)=a%(g*2) then (M:ℤ)*d else 0) := by
  split
  · rename_i r
    have t : ∀ z, ∑ c ∈ range g, producto g d a b z c=(d:ℤ) := by
      intro z
      rw [←completa p h (a*z)]
      refine sum_congr rfl fun i _ => ?_
      unfold producto
      have e : pulso g d (i+b*z)=pulso g d (i+a*z) := by
        apply mismo
        rw [Nat.add_mod,Nat.add_mod i (a*z),Nat.mul_mod b,r,←Nat.mul_mod]
      rw [e,sq]
    simp_rw [t]
    simp
  · rename_i r
    have t:=cruzada (a:=a) (b:=b) p h v pot (Ne.symm r)
    have f : ∀ z, ∑ c ∈ range (g*2), producto g d a b z c =
        2*∑ c ∈ range g, producto g d a b z c := by
      intro z
      rw [Nat.mul_two,sum_range_add,two_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold producto
      rw [Nat.add_comm g i,Nat.add_right_comm i g (a*z), Nat.add_right_comm i g (b*z),
          cambio p h,cambio p h,neg_mul_neg]
    simp_rw [f] at t
    rw [←mul_sum] at t
    omega

theorem fibras (A : Finset ℕ) {M e u : ℕ} (p : 0<u) (div : u*e=M)
    (a : ℕ) (h : ∀ b ∈ A, b<M) :
    #(A.filter fun b => b%u=a%u) ≤ e := by
  apply le_trans _ (card_range e).le
  apply card_le_card_of_injOn (fun b => b/u)
  · intro x hx
    obtain ⟨f,_⟩:=mem_filter.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm,div]; exact h x f))
  intro x hx y hy e
  have i:=(mem_filter.mp hx).2
  have j:=(mem_filter.mp hy).2
  change x/u=y/u at e
  have q:=Nat.mod_add_div x u
  rw [i,←j,e,Nat.mod_add_div] at q
  exact q.symm

def total (A : Finset ℕ) (g d z c : ℕ) : ℤ :=
  ∑ a ∈ A, pulso g d (c+a*z)

theorem ordenar (A : Finset ℕ) (M g d : ℕ) :
    ∑ z ∈ range M, ∑ c ∈ range g, (total A g d z c)^2 =
    ∑ a ∈ A, ∑ b ∈ A, ∑ z ∈ range M, ∑ c ∈ range g, producto g d a b z c := by
  simp only [total,sq,sum_mul,mul_sum,producto]
  calc
    _ = ∑ z ∈ range M, ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ range g, producto g d a b z c := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      rfl

theorem energia (A : Finset ℕ) (t : ℕ) {g d M e : ℕ} (p : 0<g) (h : d≤g)
    (v : g*2*e=M) (pot : ∃ n, g=2^n) (altura : ∀ b ∈ A,b<M) :
    ∑ z ∈ range M, ∑ c ∈ range d, (total A g d z (c+t))^2 ≤
      (A.card:ℤ)*e*M*d := by
  apply le_trans (b:=∑ z ∈ range M, ∑ c ∈ range g, (total A g d z c)^2)
  · apply sum_le_sum
    intro z _
    have i := trasladar g t (fun c => (total A g d z c)^2) (by
      intro c
      have f : total A g d z (c+g)= -(total A g d z c) := by
        unfold total
        rw [←sum_neg_distrib]
        exact sum_congr rfl fun a _ => by rw [Nat.add_right_comm,cambio p h]
      rw [f,neg_sq])
    rw [←i]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _
  rw [ordenar]
  have dv : g*2 ∣ M := ⟨e,v.symm⟩
  have f : ∀ a, ∑ b ∈ A, ∑ z ∈ range M, ∑ c ∈ range g, producto g d a b z c ≤
      (e:ℤ)*M*d := by
    intro a
    simp_rw [media p h dv pot]
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
    have b : (↑(#(A.filter fun b => b%(g*2)=a%(g*2))):ℤ)≤e := by
      exact_mod_cast fibras A (by omega) v a altura
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity)) (by positivity)
  apply le_trans (sum_le_sum fun a _ => f a)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms media
#print axioms fibras
#print axioms energia
end CuentaPar
