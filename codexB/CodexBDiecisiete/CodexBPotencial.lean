import UltimoImpar
import Mathlib.Tactic.Ring

/- Codex B, ciclo 17. Potencial entero y control de todos los recorridos
   firmados que vuelven a 17. La validación de la tabla se reduce en Lean. -/
namespace CodexBPotencial
open UltimoImpar
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

def tabla : Nat → Nat
  | 19 => 102389005771257
  | 21 => 297417220577308
  | 23 => 925341200306091
  | 25 => 2776023600918273
  | 27 => 5178153086419753
  | 29 => 11246300304044841
  | 31 => 24090794866762006
  | 33 => 47816900711531734
  | 34 => 74952637224793371
  | 35 => 92800808757419324
  | 37 => 224857911674380113
  | 38 => 223924755621739059
  | 39 => 303650108209210707
  | 41 => 674573735023140339
  | 42 => 650451461402572596
  | 43 => 910950324627632178
  | 45 => 1507779418579852062
  | 47 => 2441144127160493827
  | 49 => 3873168957634070473
  | 51 => 6032043936516488204
  | 53 => 9234491487994085541
  | 54 => 11324620799999999811
  | 55 => 18213490845624789153
  | 58 => 24595658764946067267
  | 61 => 54640472536874367459
  | 68 => 163921417610623102377
  | 82 => 1475292758495607921393
  | 84 => 1422537346087426267452
  | 91 => 4425878275486823764179
  | 136 => 358496140314432724898499
  | a => a^11

def V (a : Nat) := if a≤136 then tabla a else a^11

def descarta (a : Nat) : Prop := a<17 ∨ a=19 ∨ a=22 ∨ a=28

theorem trampa {a : Nat} (h : descarta a) : descarta (F a) := by
  unfold descarta at *
  unfold F
  split <;> omega

theorem piso {n a : Nat} (l : seguir n a=17) : 17≤a := by
  have g : ¬descarta a := by
    induction n generalizing a with
    | zero => rw [seguir] at l; rw [l];unfold descarta;omega
    | succ n ih => exact fun h => ih l (trampa h)
  unfold descarta at g;omega

def revisa (a : Nat) : Prop :=
  (17≤a → 17^11≤V a ∧ (V a≤17^11 → a=17) ∧ (a*17)^11≤18^11*V a) ∧
  (17≤a → 17≤F a → 3^(11*(a%2))*V a ≤ 2187*V (F a))

instance (a : Nat) : Decidable (revisa a) := by unfold revisa;infer_instance

theorem tabla_ok : ∀ a : Fin 274, revisa a.val := by decide

theorem paso (a : Nat) : revisa a := by
  by_cases h : a<274
  · exact tabla_ok ⟨a,h⟩
  have m : 136<F a := by unfold F;split <;> omega
  have v : V a=a^11 := ite_eq_right (by omega)
  have w : V (F a)=(F a)^11 := ite_eq_right (by omega)
  unfold revisa
  rw [v,w]
  constructor
  · intro i
    have t : 17^11<a^11 := Nat.pow_lt_pow_left (by omega) (by decide)
    refine ⟨Nat.le_of_lt t,by omega,?_⟩
    rw [Nat.mul_comm a, Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  intro i j
  rcases Nat.mod_two_eq_zero_or_one a with e|e
  · have f : a=2*F a := by unfold F;rw [ite_eq_left e];omega
    rw [e,congrArg (fun x => x^11) f]; rw [Nat.mul_pow]
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.mul_le_mul_right ((F a)^11) (by decide : 2^11≤2187)
  have l : 85*a≤57*F a := by unfold F;split <;> omega
  have b:= Nat.pow_le_pow_left l 11
  rw [Nat.mul_pow,Nat.mul_pow] at b
  rw [e,Nat.mul_one]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<57^11)
  calc
    57^11*(3^11*a^11) ≤ 2187*(85^11*a^11) := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2187*(57^11*(F a)^11) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

theorem control {d b : Nat} (r : seguir d b=17) :
    3^(11*(imp d b).length)*V b ≤ 3^(7*d)*17^11 := by
  induction d generalizing b with
  | zero => rw [seguir] at r;subst b;decide
  | succ d ih =>
    have t:=ih (b:=F b) r
    have k:=(paso b).2 (piso r) (piso (n:=d) r)
    have n : (imp (d+1) b).length=(imp d (F b)).length+b%2 := by
      rw [imp];split <;> simp <;> omega
    rw [n,Nat.mul_add,Nat.pow_add,Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ k) ?_
    rw [Nat.mul_left_comm _ 2187 (V (F b)),Nat.mul_succ 7,Nat.pow_add,
       Nat.mul_comm (3^(7*d)),Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2187 t

#print axioms tabla_ok
#print axioms paso
#print axioms control
end CodexBPotencial
