/- Levantar una palabra sin alterar sus prefijos. Una cobertura de
   residuos basta para convertir la demora en una primera caída. -/
import SufijoDiadico
namespace TrasladoSufijo
open Salidas PalabrasExcursion DosParesFinales SufijoDiadico
open AisladosDiadicos
variable {x a h k l c d M K : Nat}

def Cubre (c d A K : Nat) := ∀ b, ∃ j v, j<K ∧ Valido c d v ∧
  2^(c+2) ∣ b+3^(A+1)*j+v

theorem trasladar (x k t : Nat) :
    cuenta k (x+2^k*t)=cuenta k x ∧
    iterar k (x+2^k*t)=iterar k x+3^(cuenta k x)*t := by
  induction k generalizing x t with
  | zero => simp [cuenta,iterar]
  | succ k ih =>
    have u : (x+2^(k+1)*t)%2=x%2 := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
    have v : T (x+2^(k+1)*t)=T x+2^k*(3^(x%2)*t) := by
      rw [Nat.pow_succ',Nat.mul_assoc]
      by_cases e : x%2=0
      · rw [e,Nat.pow_zero,Nat.one_mul]; unfold T; split <;> omega
      rw [show x%2=1 by omega,Nat.pow_one,← Nat.mul_assoc (2^k),
        Nat.mul_comm (2^k) 3,Nat.mul_assoc 3]
      unfold T; split <;> omega
    obtain ⟨p,q⟩ := ih (T x) (3^(x%2)*t)
    rw [cuenta,u,cuenta,iterar,iterar,v,p,q,Nat.pow_add,Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

theorem previo (x k t i : Nat) (u : i≤k) :
    cuenta i (x+2^k*t)=cuenta i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [Nat.pow_add,Nat.mul_assoc]
  exact (trasladar x i _).1

theorem elige (f : Firme k x) (a : 3*(k+c)<x) (p : Cubre c d (cuenta k x+d) K)
    (g : 2^(k+c)≤3^(cuenta k x+d)) (t : 3^(cuenta k x+d)≤3*2^(k+c)) :
    ∃ j, j<K ∧ (Primera (x+2^k*(3*j)) (k+c+1) ∨ Primera (x+2^k*(3*j)) (k+c+2)) := by
  obtain ⟨j,v,u,r,s⟩ := p (3^d*iterar k x)
  have m := trasladar x k (3*j)
  refine ⟨j,u,SufijoDiadico.caer ?_ r ?_ (by rwa [m.1]) (by rwa [m.1]) (by omega)⟩
  · intro i b
    rw [previo _ _ _ _ b]
    exact f i b
  rw [m.2,Nat.mul_add]
  have e : 3^d*(3^(cuenta k x)*(3*j))=3^(cuenta k x+d+1)*j := by
    rw [Nat.pow_succ,Nat.pow_add]; ac_rfl
  rwa [e]

theorem aislado (f : Firme (11+l) (origen a))
    (b : 3*M+1<4*origen a) (q : origen a+2^(11+l)*(3*K)≤M)
    (s : 3*(11+l+c)<origen a) (p : Cubre c d (cuenta (11+l) (origen a)+d) K)
    (g : 2^(11+l+c)≤3^(cuenta (11+l) (origen a)+d))
    (t : 3^(cuenta (11+l) (origen a)+d)≤3*2^(11+l+c)) :
    ∃ j, j<K ∧ Aislado M (origen (a+2^l*j)) ∧
       (Primera (origen (a+2^l*j)) (11+l+c+1) ∨ Primera (origen (a+2^l*j)) (11+l+c+2)) := by
  obtain ⟨j,v,u⟩ := elige f s p g t
  have y := Nat.mul_le_mul_left (2^l) (Nat.le_of_lt v)
  rw [Nat.pow_add,Nat.mul_assoc, Nat.mul_left_comm (2^l) 3] at u q
  have e : origen (a+2^l*j)=origen a+2^11*(3*(2^l*j)) := by unfold origen; omega
  refine ⟨j,v,⟨by unfold origen; omega,by omega,?_⟩,by rwa [e]⟩
  intro z h
  exact ((aislar (terminal _) (by omega) h).mp rfl).symm

end TrasladoSufijo
#print axioms TrasladoSufijo.trasladar
#print axioms TrasladoSufijo.previo
#print axioms TrasladoSufijo.elige
#print axioms TrasladoSufijo.aislado
