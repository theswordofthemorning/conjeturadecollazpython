import DesviacionDiadica

/- Costo medio de la primera casilla alcanzada, contando desde 1.
   Se admite cualquier cota inferior v de todos los índices de llegada. -/
namespace MediaDiadica
open Finset DesviacionDiadica

def exceso (v : ℕ → ℕ) (M T : ℕ) : ℤ :=
  ∑ z ∈ range M, ((v z + 1 - T : ℕ) : ℤ)

theorem partir {A : Finset ℕ} {M b : ℕ} {v : ℕ → ℕ}
    (minimo : ∀ z<M, ∀ a ∈ A, v z ≤ (a*z+b)%M) (d : ℕ) :
    exceso v M (2*d) ≤ exceso v M (4*d) +
      (↑(malas A M d b).card:ℤ)*(2*d) := by
  have h : ∀ z ∈ range M, ((v z + 1 - 2*d : ℕ) : ℤ) ≤
      ((v z + 1 - 4*d : ℕ) : ℤ) + (if z ∈ malas A M d b then 2*(d:ℤ) else 0) := by
    intro z hz
    split
    · omega
    next p =>
      have r : v z < 2*d := by
        by_contra! k
        exact p (mem_filter.mpr ⟨hz,fun a ha =>
          le_trans k (minimo z (mem_range.mp hz) a ha)⟩)
      omega
  have l:=sum_le_sum h
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (show malas A M d b ⊆ range M from filter_subset _ _),
      sum_const,nsmul_eq_mul] at l
  exact l

theorem cola (A : Finset ℕ) (M b : ℕ) (v : ℕ → ℕ)
    (altura : ∀ a ∈ A,a<M) (ini : ∀ z<M,v z<M)
    (minimo : ∀ z<M, ∀ a ∈ A,v z ≤ (a*z+b)%M)
    (s t : ℕ) (e : M = 2^t * 2^s) :
    exceso v M (2^t)*A.card ≤ 24*(M:ℤ)^2*(2^s-1) := by
  induction s generalizing t with
  | zero =>
    have l : exceso v M (2^t)=0 := by
      simp only [pow_zero,mul_one] at e
      exact sum_eq_zero fun z hz => by
        have := ini z (mem_range.mp hz)
        rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    simp [l]
  | succ s ih =>
    cases t with
    | zero =>
      have i:=ih 1 (by rw [e]; ring)
      have r : exceso v M 1 ≤ exceso v M 2 + M := by
        have f : ∀ z ∈ range M, ((v z+1-1:ℕ):ℤ) ≤ ((v z+1-2:ℕ):ℤ)+1 :=
          fun z _ => by omega
        have j:=sum_le_sum f
        rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at j
        exact j
      have a : (A.card:ℤ) ≤ M := by
        exact_mod_cast (card_le_card (show A ⊆ range M from fun a ha => mem_range.mpr (altura a ha)) |>.trans_eq (card_range M))
      have u:=mul_le_mul_of_nonneg_right r (Int.natCast_nonneg A.card)
      have w:=mul_le_mul_of_nonneg_left a (Int.natCast_nonneg M)
      have c:=show (1:ℤ) ≤ 2^s by exact one_le_pow₀ (by decide)
      norm_num at i ⊢
      rw [pow_succ (2:ℤ) s]
      linarith only [u,i,w,mul_le_mul_of_nonneg_left c (sq_nonneg (M:ℤ)),sq_nonneg (M:ℤ)]
    | succ t =>
      let d:=2^t
      have i:=ih (t+2) (by rw [e]; ring)
      have h:=partir minimo d
      rw [show 2^(t+2)=4*d by unfold d; ring] at i
      rw [show 2^(t+1)=2*d from Nat.pow_succ']
      have f : M=d*2^(s+2):=by rw [e]; unfold d; ring
      have g:=dispersion A d M (s+2) b (by unfold d; positivity) ⟨t,rfl⟩ f altura
      have p:=mul_le_mul_of_nonneg_right g (show (0:ℤ) ≤ 2*d by positivity)
      have y : 3*(M:ℤ)*2^(2*(s+2))*(2*d)=24*(M:ℤ)^2*2^s := by
        rw [f,pow_mul']
        push_cast
        ring
      rw [y] at p
      have u:=mul_le_mul_of_nonneg_right h (Int.natCast_nonneg A.card)
      rw [pow_succ (2:ℤ) s]
      linarith only [i,p,u]


theorem primero (A : Finset ℕ) (M b : ℕ) (v : ℕ → ℕ)
    (altura : ∀ a ∈ A,a<M)
    (minimo : ∀ z<M, ∀ a ∈ A,v z ≤ (a*z+b)%M)
    (s t : ℕ) (e : M=2^t*2^s) (n : (2^s)^2≤A.card) :
    ∑ z ∈ range M, ((v z:ℤ)+1) ≤ 25*(M:ℤ)*2^t := by
  have p : 0<A.card:=lt_of_lt_of_le (by positivity) n
  obtain ⟨a,ha⟩:=card_pos.mp p
  have m:=Nat.lt_of_le_of_lt (Nat.zero_le a) (altura a ha)
  have ini := fun z hz => lt_of_le_of_lt (minimo z hz a ha) (Nat.mod_lt _ m)
  have h:=cola A M b v altura ini minimo s t e
  have f : ∑ z ∈ range M, ((v z:ℤ)+1) ≤ exceso v M (2^t)+M*(2:ℤ)^t := by
    have r : ∀ z ∈ range M, (v z:ℤ)+1 ≤ ((v z+1-2^t:ℕ):ℤ)+2^t := by
      intro z _
      have y : (v z+1:ℕ) ≤ (v z+1-2^t:ℕ)+2^t := by omega
      exact_mod_cast y
    have k:=sum_le_sum r
    unfold exceso
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at k ⊢
    exact k
  have c : ((2:ℤ)^s)^2 ≤ A.card:=by exact_mod_cast n
  have g : (M:ℤ)^2*2^s ≤ (M:ℤ)*2^t*A.card := by
    calc
      _ = (M:ℤ)*2^t*(2^s)^2 := by rw [e]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<A.card by positivity)
  have u:=mul_le_mul_of_nonneg_right f (Int.natCast_nonneg A.card)
  linarith only [h,g,u,sq_nonneg (M:ℤ)]

#print axioms partir
#print axioms cola
#print axioms primero
end MediaDiadica
