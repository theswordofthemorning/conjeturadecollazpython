/- La última fecha de fase en (3/2,27/16) anterior a uno.
   r pasos, a incrementos del peso mínimo, salto de 11 si r ≥ 8. -/
import OchoOnce
namespace Franjas.Intermedias
set_option maxHeartbeats 2000000

def opcion (r a : Nat) : Bool :=
  3^a < 2^r && 16*2^r < 27*3^a && (r < 8 || 81*2^r < 128*3^a)

theorem cinco : (List.range 10).all fun j => (List.range 11).all fun a =>
    !opcion (j+1) a || (j==6 && a==4) || (j==9 && a==6) ||
    (j==1 && a==1) || (j==4 && a==3) || (j==7 && a==5) := by decide +kernel

theorem ultima {k p r a : Nat} (u : 0<r) (v : r≤10) (b : a≤10)
    (l : BandaCuatro k p) (h : 8≤r → 81*3^p<128*2^k)
    (i : 2^(k+r)<3^(p+a) ∧ 2*3^(p+a)<3*2^(k+r)) :
    (r=7 ∧ a=4) ∨ (r=10 ∧ a=6) ∨ (r=2 ∧ a=1) ∨
    (r=5 ∧ a=3) ∨ (r=8 ∧ a=5) := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp cinco (r-1)
    (List.mem_range.mpr (by omega))) a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Nat.sub_add_cancel u] at e
  rw [Nat.pow_add,Nat.pow_add] at i
  have s : opcion r a = true := by
    simp only [opcion,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    have w := Nat.mul_lt_mul_of_pos_right l.2 (Nat.pow_pos (by decide : 0<3) (n:=a))
    have t := Nat.mul_lt_mul_of_pos_right l.1 (Nat.pow_pos (by decide : 0<3) (n:=a))
    rw [Nat.mul_assoc,Nat.mul_assoc 27] at w
    rw [Nat.mul_assoc,Nat.mul_assoc 2] at t
    refine ⟨⟨(Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp ?_,
      (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp ?_⟩, ?_⟩
    · omega
    · rw [Nat.mul_left_comm (2^k) 16,Nat.mul_left_comm (2^k) 27]
      omega
    by_cases hr : r<8
    · exact .inl hr
    have m := Nat.mul_lt_mul_of_pos_right (h (by omega)) (Nat.pow_pos (by decide : 0<3) (n:=a))
    rw [Nat.mul_assoc,Nat.mul_assoc 128] at m
    right
    apply (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp
    rw [Nat.mul_left_comm (2^k) 81,Nat.mul_left_comm (2^k) 128]
    omega
  rcases e with ((((e|e)|e)|e)|e)|e
  · simp [s] at e
  all_goals omega

theorem fases {X Y r a : Nat} (l : 3*Y<2*X ∧ 16*X<27*Y)
    (h : 8≤r → 81*X<128*Y)
    (i : Y*2^r<X*3^a ∧ 2*(X*3^a)<3*(Y*2^r))
    (casos : (r=7 ∧ a=4) ∨ (r=10 ∧ a=6) ∨ (r=2 ∧ a=1) ∨
             (r=5 ∧ a=3) ∨ (r=8 ∧ a=5)) :
    let U := X*3^a
    let V := Y*2^r
    (r=7 ∧ 2048*U < 2187*V) ∨
    (r=10 ∧ 2187*V < 2048*U ∧ 8*U<9*V) ∨
    (r=2 ∧ 9*V<8*U ∧ 64*U<81*V) ∨
    (r=5 ∧ 81*V<64*U ∧ 512*U<729*V) ∨
    (r=8 ∧ 729*V<512*U) := by
  rcases casos with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    simp [Nat.pow_succ] at h i ⊢ <;> omega

#print axioms cinco
#print axioms ultima
#print axioms fases
end Franjas.Intermedias
