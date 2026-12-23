import PrepararPar

/- The integer update on actual aligned shortcut paths, the exceptional
   bands, and a common prefix with separate initial omissions. -/
namespace MeetingStates
open VentajaPar

def T (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3*x+1)/2

def state (g x z : ℤ) : Par :=
  ⟨g, 3^g.toNat * (z+1) - 3^(-g).toNat * (x+1)⟩

private theorem oddPow (n : ℕ) (x : ℤ) :
    (3^n * x) % 2 = x % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_right_comm]
    omega

theorem parity (g x z : ℤ) :
    (state g x z).d % 2 = (z-x) % 2 := by
  simp only [state]
  rw [Int.sub_emod, oddPow, oddPow]
  omega

private theorem evenStep {x : ℤ} (h : x % 2 = 0) :
    2*(T x+1) = x+2 := by
  rw [T,if_pos h]
  omega

private theorem oddStep {x : ℤ} (h : x % 2 ≠ 0) :
    2*(T x+1) = 3*(x+1) := by
  rw [T,if_neg h]
  omega

private theorem halves {x z X Z A B r : ℤ}
    (hx : 2*(T x+1) = X) (hz : 2*(T z+1) = Z)
    (h : r = A*Z-B*X) : r/2 = A*(T z+1)-B*(T x+1) := by
  have eq : r = 2*(A*(T z+1)-B*(T x+1)) := by
    rw [h, ←hx, ←hz]
    ring
  omega

theorem update (g x z : ℤ) :
    (if x%2 = 0 then cero (state g x z) else uno (state g x z))
      = state (g+x%2-z%2) (T x) (T z) := by
  have hp := parity g x z
  by_cases hx : x%2=0
  · by_cases hz : z%2=0
    · have hd : (state g x z).d % 2 = 0 := by omega
      rw [if_pos hx, cero, if_pos hd, hx, hz, add_zero, sub_zero]
      apply congrArg (Par.mk g)
      apply halves (evenStep hx) (evenStep hz)
      simp only [state]
      ring
    · have hd : (state g x z).d % 2 ≠ 0 := by omega
      have hz1 : z%2 = 1 := by omega
      rw [if_pos hx, cero, if_neg hd, hx, hz1, add_zero]
      by_cases hg : 0 < g
      · rw [if_pos (show 0 < (state g x z).g from hg)]
        apply congrArg (Par.mk (g-1))
        apply halves (evenStep hx) (oddStep hz)
        simp only [state]
        rw [show g.toNat = (g-1).toNat+1 by omega,
            show (-g).toNat = 0 by omega,
            show (-(g-1)).toNat = 0 by omega, pow_succ]
        ring
      · rw [if_neg (show ¬0 < (state g x z).g from hg)]
        apply congrArg (Par.mk (g-1))
        apply halves (evenStep hx) (oddStep hz)
        simp only [state]
        rw [show g.toNat = 0 by omega, show (g-1).toNat = 0 by omega,
            show (-(g-1)).toNat = (-g).toNat+1 by omega, pow_succ]
        ring
  · have hx1 : x%2=1 := by omega
    by_cases hz : z%2=0
    · have hd : (state g x z).d % 2 ≠ 0 := by omega
      rw [if_neg hx, uno, if_neg hd, hx1, hz, sub_zero]
      by_cases hg : g < 0
      · rw [if_pos (show (state g x z).g < 0 from hg)]
        apply congrArg (Par.mk (g+1))
        apply halves (oddStep hx) (evenStep hz)
        simp only [state]
        rw [show g.toNat = 0 by omega, show (g+1).toNat = 0 by omega,
            show (-g).toNat = (-(g+1)).toNat+1 by omega, pow_succ]
        ring
      · rw [if_neg (show ¬(state g x z).g < 0 from hg)]
        apply congrArg (Par.mk (g+1))
        apply halves (oddStep hx) (evenStep hz)
        simp only [state]
        rw [show (g+1).toNat = g.toNat+1 by omega,
            show (-g).toNat = 0 by omega,
            show (-(g+1)).toNat = 0 by omega, pow_succ]
        ring
    · have hd : (state g x z).d % 2 = 0 := by omega
      have hz1 : z%2 = 1 := by omega
      rw [if_neg hx, uno, if_pos hd, hx1, hz1, add_sub_cancel_right]
      apply congrArg (Par.mk g)
      apply halves (oddStep hx) (oddStep hz)
      simp only [state]
      ring

theorem band (h : ℕ) (x z : ℤ) :
    ¬ dentro (state (-(h : ℤ)) x z) ↔
      3^h*(x+1) - 2^h ≤ z ∧ z < 3^h*(x+1) := by
  simp only [dentro, state, neg_neg, Int.toNat_natCast]
  rw [show (-(h : ℤ)).toNat=0 by omega, pow_zero, one_mul]
  omega

#print axioms MeetingStates.parity
#print axioms MeetingStates.update
#print axioms MeetingStates.band

theorem withDelays (G : ℤ) (Q n : ℕ) (S : Set (Par × ℕ))
    (fin : S.Finite) (good : ∀ p ∈ S, dentro p.1)
    (bound : ∀ p ∈ S, p.2 ≤ Q) :
    ∃ J ≥ Q+n, ∃ L ≥ n, ∀ p ∈ S, G ≤ (preparar (J-p.2) L p.1).g := by
  let lift (p : Par × ℕ) := racha (Q-p.2) p.1
  let U := lift '' S
  have uf : U.Finite := fin.image lift
  have ok : ∀ s ∈ U, dentro s := by
    rintro s ⟨p,hp,rfl⟩
    exact conserva_racha (good p hp) (Q-p.2)
  obtain ⟨J,hJ,L,hL,result⟩ :=
    comun G ok (uf.subset (fun _ h => h.1)) n
  refine ⟨Q+J,by omega,L,hL,?_⟩
  intro p hp
  have e : Q+J-p.2 = Q-p.2+J := by
    have := bound p hp
    omega
  rw [e,preparar,juntas]
  exact (result (lift p) ⟨p,hp,rfl⟩).1

#print axioms MeetingStates.withDelays
end MeetingStates
