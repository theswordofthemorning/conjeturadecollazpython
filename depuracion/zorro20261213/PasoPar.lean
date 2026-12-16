/- Cuando aparece un paso par, el máximo se obtiene poniéndolo al principio. -/
import PesoDesvio
namespace PasoPar
open Salidas TresUnos EntradaDirecta RachaDerecha

theorem maximo {n a : Nat} (p : peso (n+1) a<n+1) :
    2^(n+1)*(iterar (n+1) a+1)≤3^n*(a+2) := by
  induction n generalizing a with
  | zero =>
    simp only [peso,iterar,Nat.pow_zero] at p ⊢
    unfold T; split <;> omega
  | succ n ih =>
    rw [peso] at p
    rw [abrir,Nat.pow_succ' (m:=2),Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one a with h|h
    · have e := Nat.mul_le_mul_left 2 (cota (n+1) (T a))
      rw [Nat.mul_left_comm 2 (3^_),show 2*(T a+1)=a+2 by unfold T; split <;> omega] at e
      exact e
    have e := Nat.mul_le_mul_left 2 (ih (a:=T a) (by omega))
    rw [Nat.mul_left_comm 2 (3^_)] at e
    rw [Nat.pow_succ 3 n,Nat.mul_assoc (3^n)]
    exact Nat.le_trans e (Nat.mul_le_mul_left _ (by unfold T; split <;> omega))

theorem once {k A n D : Nat} (s : Sitio k A) (g : 0<k) (d : n+D=23)
    (o : 12≤D) (p : 2^D*k<iterar n A+1) : D=12 ∧ n=11 ∧ peso n A=n := by
  have v : A+2≤81*k := by rcases s with ⟨l,a,b⟩|⟨l,a,b⟩ <;> omega
  have c : ¬(2^n*(iterar n A+1)≤3^10*(A+2)) := by
    intro a
    have l := Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (n:=n) (by decide : 0<2))
    rw [← Nat.mul_assoc,← Nat.pow_add,d] at l
    omega
  have nn : n=11 := by
    by_cases e : n≤10
    · exact False.elim (c (Nat.le_trans (cota n A) (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) e) (by omega))))
    omega
  subst n
  have t := IntervaloVisitantes.limite 11 A
  have l : ¬peso 11 A<11 := fun f => c (maximo f)
  exact ⟨by omega,rfl,by omega⟩

#print axioms maximo
#print axioms once
end PasoPar
