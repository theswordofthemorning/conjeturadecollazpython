/- Compresión de varios tramos que cruzan un umbral por sitios distintos. -/
import SumaMarcas

namespace Extensiones
open Salidas TresUnos Finset

theorem momento_largo (k n : ℕ) :
    ∑ x ∈ range (2^k*n), (2:ℕ)^peso k x = 3^k*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,sum_range_add,ih,←momento_peso]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [PodaM.peso_mod,Nat.add_comm (2^k*n),Nat.add_mul_mod_self_left,←PodaM.peso_mod]

theorem imagen_larga (r n : ℕ) (hn : 0<n) :
    ((range (2^(100*r)*n)).image (iterar (100*r))).card ≤ 3*2^(99*r)*n := by
  let A := range (2^(100*r)*n)
  let B := A.filter fun x => 60*r≤peso (100*r) x
  have hh : B.card*2^(60*r)≤(2^(99*r)*n)*2^(60*r) := by
    calc B.card*2^(60*r) = ∑ _x ∈ B, (2:ℕ)^(60*r) := by simp
      _ ≤ ∑ x ∈ B, (2:ℕ)^peso (100*r) x := by
        exact sum_le_sum fun _ h => Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2
      _ ≤ ∑ x ∈ A, (2:ℕ)^peso (100*r) x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = 3^(100*r)*n := momento_largo _ _
      _ ≤ _ := by
        rw [Nat.mul_right_comm _ n,←Nat.pow_add,show 99*r+60*r=159*r by omega,Nat.pow_mul,Nat.pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have hs := Nat.le_of_mul_le_mul_right hh (Nat.two_pow_pos _)
  have hi : A.image (iterar (100*r)) ⊆
      range (2*2^(99*r)*n) ∪ B.image (iterar (100*r)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases he : 60*r≤peso (100*r) x
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩)
    apply mem_union_left
    apply mem_range.mpr
    have h1 : x<2^(100*r)*n := mem_range.mp hx
    have h2 := (PodaM.intervalo (100*r) x).2
    have h3 := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (100*r) (peso (100*r) x))
    have h4 : 3^(peso (100*r) x)≤2^(99*r) := by
      apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (by omega : peso (100*r) x≤60*r))
      rw [Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have := Nat.le_mul_of_pos_right (2^(100*r)) hn
    have hv := Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul h4
      (show x+2^(100*r-peso (100*r) x)≤2^(100*r)*n*2 by omega))
    rw [show 2^(99*r)*(2^(100*r)*n*2)=2^(100*r)*(2*2^(99*r)*n) by ac_rfl] at hv
    exact Nat.lt_of_mul_lt_mul_left hv
  have hu := (card_le_card hi).trans (card_union_le _ _)
  rw [card_range,Nat.mul_assoc] at hu
  have := card_image_le (s:=B) (f:=iterar (100*r))
  rw [Nat.mul_assoc 3]
  change (A.image (iterar (100*r))).card ≤ _
  omega

def Entradas (Y : ℕ) (Z : Finset ℕ) (a l : ℕ → ℕ) :=
  ∀ z ∈ Z, z<Y ∧ iterar (l z) (a z)=z ∧ ∀ i, i<l z → Y ≤ iterar i (a z)

def eventos (Z : Finset ℕ) (l : ℕ → ℕ) :=
  Z.biUnion fun z => (range (l z)).image fun i => (z,i)

def sitioEvento (a : ℕ → ℕ) (p : ℕ × ℕ) := iterar p.2 (a p.1)

theorem en_eventos {Z : Finset ℕ} {l : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ eventos Z l ↔ p.1 ∈ Z ∧ p.2<l p.1 := by
  rcases p with ⟨z,j⟩
  simp [eventos]

theorem unica_entrada {Y : ℕ} {Z : Finset ℕ} {a l : ℕ → ℕ} (h : Entradas Y Z a l)
    {z w i j : ℕ} (hz : z ∈ Z) (hw : w ∈ Z) (hi : i<l z) (hj : j<l w)
    (he : iterar i (a z)=iterar j (a w)) : z=w ∧ i=j := by
  obtain ⟨hz1,hz2,hz3⟩ := h z hz
  obtain ⟨hw1,hw2,hw3⟩ := h w hw
  have hh := congrArg (iterar (l z-i)) he
  rw [←sumar,←sumar,show i+(l z-i)=l z by omega,hz2] at hh
  rcases Nat.lt_trichotomy (l z-i) (l w-j) with hr|hr|hr
  · have := hw3 (j+(l z-i)) (by omega)
    omega
  · rw [show j+(l z-i)=l w by omega,hw2] at hh
    subst w
    exact ⟨rfl,by omega⟩
  have hg := congrArg (iterar (l w-j)) he
  rw [←sumar,←sumar,show j+(l w-j)=l w by omega,hw2] at hg
  have := hz3 (i+(l w-j)) (by omega)
  omega

theorem contar_eventos {Y : ℕ} {Z : Finset ℕ} {a l : ℕ → ℕ} (h : Entradas Y Z a l)
    (R k : ℕ) :
    ((eventos Z l).filter fun p => sitioEvento a p<R).card ≤
      ((range R).image (iterar k)).card+Z.card*k := by
  let A := (eventos Z l).filter fun p => sitioEvento a p<R
  let B := A.filter fun p => p.2+k<l p.1
  let f := fun p : ℕ × ℕ => iterar (p.2+k) (a p.1)
  have hu : Set.InjOn f ↑B := by
    intro p hp q hq he
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
    have hz := (en_eventos.mp (mem_filter.mp hp1).1).1
    have hw := (en_eventos.mp (mem_filter.mp hq1).1).1
    obtain ⟨hn,hk⟩ := unica_entrada h hz hw hp2 hq2 he
    exact Prod.ext hn (Nat.add_right_cancel hk)
  have he : B.image f ⊆ (range R).image (iterar k) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨sitioEvento a p,mem_range.mpr (mem_filter.mp (mem_filter.mp hp).1).2,
      (sumar p.2 k (a p.1)).symm⟩
  have hb := card_le_card he
  rw [card_image_of_injOn hu] at hb
  let g := fun p : ℕ × ℕ => (p.1,l p.1-1-p.2)
  have hc : A ⊆ B ∪ ((Z ×ˢ range k).image g) := by
    intro p hp
    by_cases hl : p.2+k<l p.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hl⟩)
    obtain ⟨hz,hj⟩ := en_eventos.mp (mem_filter.mp hp).1
    refine mem_union_right _ (mem_image.mpr ⟨(p.1,l p.1-1-p.2),?_,?_⟩)
    · exact mem_product.mpr ⟨hz,mem_range.mpr (by dsimp; omega)⟩
    exact Prod.ext rfl (by simp only [g]; omega)
  have hh := (card_le_card hc).trans (card_union_le _ _)
  have hg := card_image_le (s:=Z ×ˢ range k) (f:=g)
  rw [card_product,card_range] at hg
  change A.card ≤ _
  omega

theorem por_banda {Y : ℕ} {Z : Finset ℕ} {a l : ℕ → ℕ} (h : Entradas Y Z a l)
    {m n : ℕ} (hn : n≤m) (j : ℕ) :
    ((eventos Z l).filter fun p => sitioEvento a p<2^(100*(m+j+1))).card ≤
      3*2^(100*m+99*j+100-n)+Z.card*(100*(n+j)) := by
  have hh := contar_eventos h (2^(100*(m+j+1))) (100*(n+j))
  have hg := imagen_larga (n+j) (2^(100*(m+1-n))) (Nat.two_pow_pos _)
  rw [←Nat.pow_add,show 100*(n+j)+100*(m+1-n)=100*(m+j+1) by omega,
    Nat.mul_assoc 3,←Nat.pow_add,show 99*(n+j)+100*(m+1-n)=100*m+99*j+100-n by omega] at hg
  exact hh.trans (Nat.add_le_add_right hg _)

end Extensiones

#print axioms Extensiones.momento_largo
#print axioms Extensiones.imagen_larga
#print axioms Extensiones.unica_entrada
#print axioms Extensiones.contar_eventos
#print axioms Extensiones.por_banda
