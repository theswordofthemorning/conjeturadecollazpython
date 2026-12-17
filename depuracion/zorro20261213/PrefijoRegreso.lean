/- Realización en progresiones impares de los regresos con barrera
   de un medio. Cota simultánea de todos los iterados intermedios. -/
import BalotaRegreso
namespace PrefijoRegreso
open Salidas PalabrasExcursion ProductoPalabras BalotaRegreso
variable {k l e d x i : Nat}

def Suave (k x : Nat) := ∀ i, i≤k → 2*cuenta i x≤i
def Vuelta (k l x : Nat) := cuenta k x=l ∧ Suave k x

theorem estable (k l) : Estable k (Vuelta k l) := by
  intro y t p
  refine ⟨(TrasladoSufijo.trasladar y k t).1.trans p.1,?_⟩
  intro j a
  rw [TrasladoSufijo.previo _ _ _ _ a]
  exact p.2 j a

theorem ampliar (g : e≤1) (a : 2*(l+e)≤k+1) (p : Bloque k d (Vuelta k l)) :
    Bloque (k+1) d (fun x => Vuelta (k+1) (l+e) x ∧ iterar k x%2=e) := by
  have u : Bloque (k+1) (d*1) (fun x => Vuelta (k+1) (l+e) x ∧ iterar k x%2=e) := by
    apply producto p (estable _ _) (letra g)
    intro y q b
    refine ⟨⟨by rw [BalanceImpares.anadir,q.1,b],?_⟩,b⟩
    intro j t
    by_cases h : j=k+1
    · subst j
      rw [BalanceImpares.anadir,q.1,b]
      exact a
    exact q.2 j (by omega)
  rwa [Nat.mul_one] at u

theorem realizar (k l : Nat) : Bloque k (buenas k l) (Vuelta k l) := by
  induction k generalizing l with
  | zero =>
    rw [buenas]
    apply olvida (peso 0 l)
    intro y b
    refine ⟨b,fun i a => ?_⟩
    rw [show i=0 by omega,cuenta]
    decide
  | succ k ih =>
    cases l with
    | zero =>
      rw [show buenas (k+1) 0=buenas k 0 by rw [vacia,vacia]]
      exact olvida (ampliar (by decide : 0≤1) (by omega) (ih 0)) (fun _ p => p.1)
    | succ l =>
      rw [buenas]
      split
      · rename_i t
        have a := ampliar (by decide : 1≤1) t (ih l)
        have b := ampliar (by decide : 0≤1) t (ih (l+1))
        exact juntar a b (fun _ u v => by have := u.2; have := v.2; omega)
          (fun _ e => e.elim And.left And.left)
      exact fun a b g => ninguno _

theorem margen (p : 2*l≤i) (g : 0<i) : 4*3^l≤3*2^i := by
  cases l with
  | zero =>
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i by omega)
    omega
  | succ l =>
    have a : 3^l≤2^(2*l) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*l+2≤i)
    rw [Nat.pow_add] at b
    rw [Nat.pow_succ]
    omega

theorem bajo (p : Suave k x) (u : 3*2^k≤x) (g : 0<i) (t : i≤k) :
    iterar i x<x := by
  have a := margen (p i t) g
  have b := Nat.pow_le_pow_right (by decide : 0<2) t
  have c := Nat.mul_lt_mul_of_pos_left (RetornoExcursion.final i x) (by decide : 0<4)
  apply Nat.lt_of_mul_lt_mul_left (a:=4*2^i)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  refine Nat.lt_of_lt_of_le c ?_
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ a) ?_
  rw [Nat.mul_comm 3,Nat.mul_assoc,Nat.mul_left_comm 4]
  exact Nat.mul_le_mul_left _ (by omega)

end PrefijoRegreso
#print axioms PrefijoRegreso.realizar
#print axioms PrefijoRegreso.margen
#print axioms PrefijoRegreso.bajo
