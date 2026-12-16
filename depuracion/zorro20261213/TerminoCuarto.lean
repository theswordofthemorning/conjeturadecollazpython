/- R(x)=9x+2 conserva el centro formal −1/4. El numerador tras t pasos
   se escribe sobre 4·2^t. Ningún numerador es múltiplo de tres. -/
import TerminosSalidas
namespace TerminoCuarto
open Salidas Reinicios
set_option maxHeartbeats 1800000
attribute [local irreducible] iterar peso T

inductive Firma : Nat → Nat → Int → Prop where
  | inicio : Firma 0 0 (-1)
  | par {d w C} : Firma d w C → Firma (d+1) w C
  | impar {d w C} : Firma d w C → Firma (d+1) (w+1) (3*C+4*2^d)

theorem unidad {d w C} (t : Firma d w C) : C%3≠0 ∧ (C+3^w)%4=0 := by
  induction t with
  | inicio => decide
  | par _ ih => exact ih
  | @impar d w C _ ih =>
    have e : (2:Int)^d%3≠0 := by
      intro h
      obtain ⟨u,hu⟩ := TerminosSalidas.quitar d (2^d/3) 1 (by omega)
      omega
    rw [Int.pow_succ]
    omega

theorem tamano {d w C} (t : Firma d w C) :
    -((4:Int)*2^d*3^w) ≤ C ∧ C≤4*2^d*3^w := by
  induction t with
  | inicio => decide
  | @par d w C _ ih =>
    rw [Int.pow_succ 2]
    grind
  | @impar d w C _ ih =>
    have a : (1:Int)≤3^w := by have : (0:Int)<3^w := Int.pow_pos (by decide); omega
    have b := Int.mul_le_mul_of_nonneg_left a
      (show (0:Int) ≤ 2^d from Int.le_of_lt (Int.pow_pos (by decide)))
    rw [Int.pow_succ 2,Int.pow_succ 3]
    grind

def Realiza (t w x y : Nat) (C : Int) :=
  3^w*(4*(x:Int)+1)+C=4*2^t*(y:Int)

theorem fisica (x d : Nat) :
    ∃ C, Firma d (peso d x) C ∧ Realiza d (peso d x) x (iterar d x) C := by
  induction d with
  | zero => rw [peso,iterar]; exact ⟨-1,Firma.inicio,by simp [Realiza]; omega⟩
  | succ d ih =>
    obtain ⟨C,t,h⟩ := ih
    rw [(AlturaVecinas.ultimo d x).1,(AlturaVecinas.ultimo d x).2]
    rcases AlturaVecinas.marcha (iterar d x) with ⟨p,b⟩|⟨p,b⟩
    · rw [p,Nat.add_zero]
      refine ⟨_,t.par,?_⟩
      unfold Realiza at *
      have e : ((iterar d x:Int))=2*(T (iterar d x):Int) := by omega
      simp only [Nat.add_zero]
      rw [h,e,Int.pow_succ]
      ac_rfl
    · rw [p]
      refine ⟨_,t.impar,?_⟩
      unfold Realiza at *
      have e : 3*((iterar d x:Int))+1=2*(T (iterar d x):Int) := by omega
      rw [Int.pow_succ 3,Int.pow_succ 2]
      grind

theorem legal {d w C} (t : Firma d w C) (x : Nat) {y : Nat} (h : Realiza d w x y C) :
    iterar d x=y ∧ peso d x=w := by
  unfold Realiza at h
  induction t generalizing y with
  | inicio => simp [iterar,peso] at *; omega
  | @par d w C t ih =>
    rw [Int.pow_succ 2,←Int.mul_assoc 4,Int.mul_assoc (4*2^d)] at h
    obtain ⟨a,b⟩ := ih (y:=2*y) (by simpa using h)
    rw [(AlturaVecinas.ultimo d x).1,(AlturaVecinas.ultimo d x).2,a,b]
    unfold T
    split <;> omega
  | @impar d w C t ih =>
    have e : 3*(3^w*(4*(x:Int)+1)+C)=2^(d+2)*(2*(y:Int)-1) := by
      rw [Int.pow_succ' 3,Int.mul_assoc 3,Int.pow_succ 2] at h
      rw [Int.pow_add]
      grind
    obtain ⟨u,hu⟩ := TerminosSalidas.quitar _ _ _ e
    let v := u.toNat
    have hv : (u:Int)=v := by unfold v; omega
    have f : 3^w*(4*(x:Int)+1)+C=4*2^d*(v:Int) := by
      rw [hu,hv,Int.mul_left_comm (2^(d+2)) 3,Int.pow_add] at e
      grind
    obtain ⟨a,b⟩ := ih f
    rw [(AlturaVecinas.ultimo d x).1,(AlturaVecinas.ultimo d x).2,a,b]
    unfold T
    split <;> omega

#print axioms unidad
#print axioms tamano
#print axioms fisica
#print axioms legal
end TerminoCuarto
