/- Los sufijos con peso w+4 y resto 21·3^w−m, para 1≤w y D≤14. -/
import MoldeFino
namespace TablaMolde
open Salidas TresUnos EntradaDirecta MoldeFino

def Caso (D b w m : Nat) : Prop :=
  (w=1 ∧ m=2 ∧ 12≤D ∧ (D=12 → b=1025)) ∨
  (w=2 ∧ m=4 ∧ D=14 ∧ (b=4153 ∨ b=4155))

instance (D b w m : Nat) : Decidable (Caso D b w m) := by unfold Caso; infer_instance

def verificar (D b : Nat) : Bool :=
  let w := peso D b - 4
  let m := 21*3^w - iterar D b
  decide (0<w → 2≤m → m≤2^w → Breve w m → Caso D b w m)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def fila (D : Nat) := (List.range (21*2^D/81)).all (verificar D)

theorem corta : (List.range 13).all fila=true := by decide +kernel
theorem trece : fila 13=true := by decide +kernel
theorem catorce : fila 14=true := by decide +kernel

theorem clasificar {D b C w m : Nat} (h : D≤14) (a : 0<w) (t : Fino w m)
    (c : C+m=21*3^w) (y : iterar D b=C) (p : peso D b=w+4) :
    Caso D b w m := by
  have u := techo D b
  rw [y,p,Nat.pow_add,show 3^4=81 by decide,Nat.mul_assoc] at u
  have x := Nat.le_trans u (Nat.mul_le_mul_left _ (show C+1≤21*3^w by have := t.1; omega))
  rw [Nat.mul_comm 21,Nat.mul_left_comm (2^D),Nat.mul_comm (2^D) 21] at x
  have z := Nat.le_of_mul_le_mul_left x (Nat.pow_pos (by decide))
  have r : fila D=true := by
    rcases (show D<13 ∨ D=13 ∨ D=14 by omega) with d|d|d
    · exact List.all_eq_true.mp corta D (List.mem_range.mpr d)
    · exact d ▸ trece
    · exact d ▸ catorce
  have g := List.all_eq_true.mp r b (List.mem_range.mpr (by omega))
  unfold verificar at g
  simp only [p,y,Nat.add_sub_cancel,show 21*3^w-C=m by omega,decide_eq_true_eq] at g
  exact g a (t.2.2.2 a) t.2.1 t.2.2.1

#print axioms corta
#print axioms trece
#print axioms catorce
#print axioms clasificar
end TablaMolde
