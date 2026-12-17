/- La altura necesaria para impedir incluso las entradas de coste cero. -/
import TresRamas
namespace UmbralVisitante
open Salidas TresUnos

theorem unidades {x : Nat} (h : x%3≠0) (i : Nat) :
    (iterar i x)%3≠0 := by
  induction i generalizing x with
  | zero => exact h
  | succ i ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

-- Error del producto de pendientes, medido tras multiplicar por 2^i.
theorem error (i x : Nat) :
    2^i * iterar i x + 2^i ≤ 3^(peso i x)*x + 3^i := by
  induction i generalizing x with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have a : peso i (T x) ≤ i := by
      suffices ∀ y, peso i y ≤ i from this (T x)
      clear ih
      induction i with
      | zero => simp [peso]
      | succ i hi =>
        intro y
        rw [peso]
        have := hi (T y)
        omega
    have b := Nat.pow_le_pow_right (by decide : 0<3) a
    have c := ih (T x)
    rw [iterar,peso,Nat.pow_add 3,Nat.pow_succ' (m:=2),Nat.pow_succ' (m:=3),
        Nat.mul_assoc 2]
    by_cases h : x%2=0
    · rw [h,Nat.pow_zero,Nat.mul_one]
      have t : x=2*T x := by unfold T; split <;> omega
      have u := congrArg (fun n => 3^(peso i (T x))*n) t
      rw [Nat.mul_left_comm _ 2] at u
      omega
    · rw [show x%2=1 by omega,Nat.pow_one,Nat.mul_assoc _ 3]
      have t : 3*x+1=2*T x := by unfold T; split <;> omega
      have u := congrArg (fun n => 3^(peso i (T x))*n) t
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at u
      omega

def SinEntrada (x k : Nat) : Prop :=
    ∀ i e, i%2=1 → i<k → 1≤e → e≤6 → 9*i+7=2^e*x → False

theorem necesario {n x k : Nat} (hx : x%3≠0)
    (no : SinEntrada (iterar n x) k) :
    2^n*(9*k+7) ≤ 64*(3^(peso n x)*x+3^n) := by
  have u : 9*k+7 ≤ 64*iterar n x := by
    by_cases h : 64*iterar n x < 9*k+7
    · obtain ⟨i,e,a,b,c,d,f,_⟩ := TresRamas.visitante (unidades hx n) h
      exact False.elim (no i e a b c d f)
    · omega
  have v := Nat.mul_le_mul_left (2^n) u
  rw [Nat.mul_left_comm _ 64] at v
  have := error n x
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  omega

def suma := (SalidaCruce.niveles.map (fun j => 47^j * 78^(29-j))).sum

theorem riesgo :
    2*(suma*(78^4-47^4) + 11*47^8*78^25) < 78^29*(78^4-47^4) := by
  decide +kernel

-- Cotas racionales de los logaritmos y de la entropía en los extremos.
theorem limites :
    3^10000 > 2^15849 ∧ 3^200 < 2^317 ∧
    61576*1585 < 976*100000 ∧
    (621376-15000)*15849 > (976000-15000)*10000 ∧
    5000^5000 > 2^4751 * 3153^3153 * 1847^1847 ∧
    4000^8000 < 2^7637 * 2499^4998 * 1501^3002 := by decide +kernel

#print axioms unidades
#print axioms error
#print axioms necesario
#print axioms riesgo
#print axioms limites
end UmbralVisitante

namespace UmbralVisitante
open Salidas TresUnos

-- Para aplicar el test de seis mitades a una antepasada múltiplo de tres
-- se sigue su propio camino hasta una unidad.
theorem primera {a x n : Nat} (hx : x%3≠0) (h : iterar n a=x) :
    ∃ u j, u%3≠0 ∧ 2*u≤3*a+1 ∧ iterar j u=x ∧ peso j u≤peso n a := by
  induction n generalizing a with
  | zero =>
    change a=x at h
    exact ⟨a,0,by omega,by omega,h,Nat.le_refl _⟩
  | succ n ih =>
    rw [iterar] at h
    rw [peso]
    by_cases e : (T a)%3≠0
    · refine ⟨T a,n,e,?_,h,by omega⟩
      unfold T
      split <;> omega
    · obtain ⟨u,j,c,d,g,w⟩ := ih h
      have t : T a≤a := by unfold T at *; split at e <;> split <;> omega
      exact ⟨u,j,c,by omega,g,by omega⟩

theorem mitades (e j x : Nat) : peso (e+j) (2^e*x)=peso j x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.succ_add,peso,Nat.pow_succ',Nat.mul_assoc]
    have d : T (2*(2^e*x))=2^e*x := paso _ (Or.inl rfl)
    rw [d,ih]
    omega

theorem antecedente {a k x n : Nat} (hx : x%3≠0) (h : iterar n a=x)
    (p : 96*a+32<9*k+7) :
    ∃ i j, i%2=1 ∧ i<k ∧ iterar j (9*i+7)=x ∧ peso j (9*i+7)≤peso n a := by
  obtain ⟨u,j,c,d,g,w⟩ := primera hx h
  obtain ⟨i,e,r,t,_,_,q,f⟩ := TresRamas.visitante (k:=k) c (by omega)
  refine ⟨i,e+j,r,t,?_,?_⟩
  · rw [sumar,f,g]
  · rw [q,mitades]; exact w

#print axioms primera
#print axioms mitades
#print axioms antecedente
end UmbralVisitante
