/- Fechas con fase en (3/2,27/16). La primera vuelta usa 8 u 11 entradas. -/
import VisitaIntermedia
namespace Franjas.Intermedias
set_option maxHeartbeats 2000000

theorem noTres (k : Nat) : 2^k%3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    have t := Nat.mod_lt (2^k) (by decide : 0<3)
    generalize 2^k%3=x at t ih ⊢
    omega

theorem ochoOnce {k p : Nat} (m : BandaCuatro k p) :
    (81*3^p>128*2^k ∧ BandaCuatro (k+8) (p+5)) ∨
    (81*3^p<128*2^k ∧ BandaCuatro (k+11) (p+7)) := by
  have e : 81*3^p≠128*2^k := by
    intro e
    apply noTres (k+7)
    rw [Nat.pow_add,Nat.mul_comm,show 2^7=128 by decide,←e,Nat.mul_mod]
    simp
  simp only [BandaCuatro,Nat.pow_add,Nat.mul_comm (3^p) (3^5),
    Nat.mul_comm (3^p) (3^7),Nat.mul_comm (2^k) (2^8),
    Nat.mul_comm (2^k) (2^11),← Nat.mul_assoc] at *
  omega

def posible (g a : Nat) : Bool :=
  8*2^g < 9*3^a && 8*3^a < 9*2^g

theorem serie : (List.range 11).all fun g => (List.range 12).all fun a =>
    !posible (g+1) a || (g==7 && a==5) || (g==10 && a==7) := by decide +kernel

theorem corta {k p g a : Nat} (u : 0<g) (v : g≤11) (b : a≤11)
    (l : BandaCuatro k p) (r : BandaCuatro (k+g) (p+a)) :
    g=8 ∧ a=5 ∨ g=11 ∧ a=7 := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp serie (g-1)
    (List.mem_range.mpr (by omega))) a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Nat.sub_add_cancel u] at e
  unfold BandaCuatro at l r
  rw [Nat.pow_add,Nat.pow_add] at r
  have s : posible g a = true := by
    simp only [posible,Bool.and_eq_true,decide_eq_true_eq]
    have w := Nat.mul_lt_mul_of_pos_right l.2 (Nat.pow_pos (by decide : 0<3) (n:=a))
    have t := Nat.mul_lt_mul_of_pos_right l.1 (Nat.pow_pos (by decide : 0<3) (n:=a))
    rw [Nat.mul_assoc,Nat.mul_assoc 27] at w
    rw [Nat.mul_assoc,Nat.mul_assoc 2] at t
    constructor
    · apply (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp
      rw [Nat.mul_left_comm (2^k) 8,Nat.mul_left_comm (2^k) 9]
      omega
    · apply (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp
      rw [Nat.mul_left_comm (2^k) 8,Nat.mul_left_comm (2^k) 9]
      omega
  rcases e with (e|e)|e
  · simp [s] at e
  · exact .inl ⟨by omega,e.2⟩
  exact .inr ⟨by omega,e.2⟩

#print axioms ochoOnce
#print axioms serie
#print axioms corta
end Franjas.Intermedias
