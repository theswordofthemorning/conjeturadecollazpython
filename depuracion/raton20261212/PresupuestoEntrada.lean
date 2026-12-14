/- Suma uniforme de los costes de un camino por cada puerta de entrada distinta. -/
import ImagenesEntrada

namespace Extensiones
open Salidas TresUnos Finset

def cuota (m n c : ℕ) := 3*2^(100*m+100-n)+c*(100*(n+1))

theorem escalonar (j n : ℕ) : n+j≤(n+1)*2^(99*j) := by
  have hl : j < 2^(99*j) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  have := Nat.le_mul_of_pos_right n (Nat.two_pow_pos (99*j))
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem coste_banda {Y : ℕ} {Z : Finset ℕ} {a l : ℕ → ℕ} (h : Entradas Y Z a l)
    {m n : ℕ} (hn : n≤m) (j : ℕ) :
    (∑ p ∈ (eventos Z l).filter (fun p => 2^(100*(m+j)) ≤ sitioEvento a p ∧
      sitioEvento a p<2^(100*(m+j+1))), (1:ℝ)/sitioEvento a p) * 2^(100*m+j) ≤
        cuota m n Z.card := by
  let B := (eventos Z l).filter (fun p => 2^(100*(m+j)) ≤ sitioEvento a p ∧
    sitioEvento a p<2^(100*(m+j+1)))
  have hc : B.card≤cuota m n Z.card*2^(99*j) := by
    refine Nat.le_trans (Nat.le_trans (card_le_card ?_) (por_banda h hn j)) ?_
    · intro p hp
      obtain ⟨hp,_,hu⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,hu⟩
    unfold cuota
    rw [Nat.add_mul,Nat.mul_assoc 3,←Nat.pow_add,
      show 100*m+100-n+99*j=100*m+99*j+100-n by omega,
      Nat.mul_assoc Z.card, Nat.mul_assoc 100]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 100 (escalonar j n))) _
  have he : (∑ p ∈ B, (1:ℝ)/sitioEvento a p)*2^(100*(m+j)) ≤ (B.card:ℝ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _p ∈ B, (1:ℝ) := by
        apply sum_le_sum
        intro p hp
        have ht : (2:ℝ)^(100*(m+j)) ≤ sitioEvento a p := by exact_mod_cast (mem_filter.mp hp).2.1
        have hx : 0 < (sitioEvento a p:ℝ) := lt_of_lt_of_le (by positivity) ht
        rw [one_div,mul_comm,←div_eq_mul_inv,div_le_one hx]
        exact ht
      _ = _ := by simp
  have hb : (B.card:ℝ)≤(cuota m n Z.card:ℝ)*2^(99*j) := by exact_mod_cast hc
  have ht := he.trans hb
  rw [show 100*(m+j)=100*m+j+99*j by omega,pow_add,←mul_assoc] at ht
  exact (mul_le_mul_iff_left₀ (show (0:ℝ)<2^(99*j) by positivity)).mp ht

theorem suma_entradas {Y : ℕ} {Z : Finset ℕ} {a l : ℕ → ℕ} (h : Entradas Y Z a l)
    {m n : ℕ} (hm : 2^(100*m)≤Y) (hn : n≤m) :
    (∑ p ∈ eventos Z l, (1:ℝ)/sitioEvento a p)*2^(100*m) ≤ 2*cuota m n Z.card := by
  let S := fun d => ∑ p ∈ (eventos Z l).filter (fun p => sitioEvento a p<2^(100*(m+d))),
    (1:ℝ)/sitioEvento a p
  let C : ℝ := cuota m n Z.card
  have hg (d : ℕ) : S d * 2^(100*m+d) + 2*C ≤ 2*C*2^d := by
    induction d with
    | zero =>
      have hz : ((eventos Z l).filter fun p => sitioEvento a p<2^(100*(m+0)))=∅ := by
        ext p
        simp only [mem_filter,notMem_empty,iff_false]
        intro he
        obtain ⟨hz,hi⟩ := en_eventos.mp he.1
        exact (Nat.not_le_of_lt he.2) (hm.trans ((h p.1 hz).2.2 _ hi))
      unfold S
      rw [hz]
      simp
    | succ d ih =>
      let A := (eventos Z l).filter fun p => sitioEvento a p<2^(100*(m+d))
      let B := (eventos Z l).filter fun p => 2^(100*(m+d))≤sitioEvento a p ∧
        sitioEvento a p<2^(100*(m+d+1))
      have he : ((eventos Z l).filter fun p => sitioEvento a p<2^(100*(m+(d+1))))=A ∪ B := by
        have hh : (2:ℕ)^(100*(m+d))≤2^(100*(m+d+1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        ext p
        simp only [A,B,mem_filter,mem_union,←Nat.add_assoc]
        by_cases hr : p ∈ eventos Z l
        · simp only [hr,true_and]
          omega
        simp [hr]
      have hd : Disjoint A B := by
        rw [disjoint_left]
        intro p hp hk
        exact Nat.not_le_of_lt (mem_filter.mp hp).2 (mem_filter.mp hk).2.1
      have hs := coste_banda h hn d
      change (∑ p ∈ B, (1:ℝ)/sitioEvento a p) * 2^(100*m+d) ≤ C at hs
      change (∑ p ∈ A, (1:ℝ)/sitioEvento a p) * 2^(100*m+d) + 2*C ≤ 2*C*2^d at ih
      unfold S
      rw [he,sum_union hd,←Nat.add_assoc,pow_succ,pow_succ]
      linarith only [ih,hs]
  let v := (eventos Z l).sup (sitioEvento a)
  have hf : ((eventos Z l).filter fun p => sitioEvento a p<2^(100*(m+v)))=eventos Z l := by
    apply filter_eq_self.mpr
    intro p hp
    have ht : sitioEvento a p ≤ v := le_sup (f:=sitioEvento a) hp
    exact Nat.lt_of_le_of_lt ht (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hh := hg v
  unfold S at hh
  rw [hf,pow_add,←mul_assoc] at hh
  have hp : 0≤C := by unfold C; positivity
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^v by positivity)).mp
  change _ ≤ 2*C*2^v
  linarith only [hh,hp]

end Extensiones

#print axioms Extensiones.coste_banda
#print axioms Extensiones.suma_entradas
