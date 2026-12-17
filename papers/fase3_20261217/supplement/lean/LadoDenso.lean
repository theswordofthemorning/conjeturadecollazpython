/- La misma recurrencia realiza los prefijos y los sufijos,
   añadiendo una paridad en el extremo opuesto. -/
import CuentaDensa
namespace LadoDenso
open Salidas PalabrasExcursion ProductoPalabras CuentaDensa
variable {n k w e : Nat} {s : Bool}

def Lado (s : Bool) (n w x : Nat) :=
  cuenta n x=w ∧ ∀ i, i≤n →
    if s then 2*(n-i)≤3*(w-cuenta i x) else 2*i≤3*cuenta i x

def bit (s : Bool) (n x : Nat) :=
  if s then x%2 else iterar n x%2

theorem estable (s n w) : Estable n (Lado s n w) := by
  intro x u t
  refine ⟨(TrasladoSufijo.trasladar x n u).1.trans t.1,?_⟩
  intro i b
  rw [TrasladoSufijo.previo _ _ _ _ b]
  exact t.2 i b

theorem ampliar (g : e≤1) (a : 2*(n+1)≤3*(w+e)) (p : Bloque n k (Lado s n w)) :
    Bloque (n+1) k (fun x => Lado s (n+1) (w+e) x ∧ bit s n x=e) := by
  cases s with
  | false =>
    have u : Bloque (n+1) (k*1) (fun x => Lado false (n+1) (w+e) x ∧ bit false n x=e) := by
      apply producto p (estable _ _ _) (letra g)
      intro x t b
      refine ⟨⟨by rw [BalanceImpares.anadir,t.1,b],?_⟩,b⟩
      intro i r
      by_cases h : i=n+1
      · subst i
        rw [BalanceImpares.anadir,t.1,b]
        exact a
      exact t.2 i (by omega)
    rwa [Nat.mul_one] at u
  | true =>
    have u : Bloque (1+n) (1*k) (fun x => Lado true (n+1) (w+e) x ∧ bit true n x=e) := by
      apply producto (letra g) (fija e) p
      intro x b t
      change Lado true n w (T x) at t
      refine ⟨⟨by rw [cuenta,t.1,b],?_⟩,b⟩
      intro i r
      cases i with
      | zero => simpa [cuenta] using a
      | succ i =>
        have v : 2*(n-i)≤3*(w-cuenta i (T x)) := t.2 i (by omega)
        simp only [if_true,cuenta,b,Nat.add_sub_add_right]
        exact v
    rwa [Nat.add_comm 1,Nat.one_mul] at u

theorem realizar (s : Bool) (n w : Nat) : Bloque n (buenas n w) (Lado s n w) := by
  induction n generalizing w with
  | zero =>
    rw [buenas]
    apply olvida (peso 0 w)
    intro x b
    exact ⟨b,fun i u => by split <;> omega⟩
  | succ n ih =>
    cases w with
    | zero => exact fun a b g => ninguno _
    | succ w =>
      rw [buenas]
      split
      · rename_i t
        have a := ampliar (by decide : 1≤1) t (ih w)
        have b := ampliar (by decide : 0≤1) t (ih (w+1))
        exact juntar a b (fun _ u v => by have := u.2; have := v.2; omega)
          (fun _ e => e.elim And.left And.left)
      exact fun a b g => ninguno _

end LadoDenso
#print axioms LadoDenso.estable
#print axioms LadoDenso.ampliar
#print axioms LadoDenso.realizar
