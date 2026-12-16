/- Una enumeración inyectiva y exhaustiva de cada fibra.
   Para y_m son 7+2ν₃(4m+1) términos. -/
import FibraRegreso
namespace CuentaRegreso
open RegresoTotal RetornoElegido FibraRegreso

def Cuenta (j n : Nat) :=
  ∃ f : Fin n → Nat, (∀ i k, f i=f k → i=k) ∧
    ∀ l, (∃ t, Primero l j t) ↔ ∃ i, f i=l

theorem factor (n : Nat) (u : 0<n) : ∃ e v, n=3^e*v ∧ v%3≠0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : n%3=0
    · obtain ⟨e,v,h,o⟩ := ih (n/3) (by omega) (by omega)
      exact ⟨e+1,v,by rw [Nat.pow_succ',Nat.mul_assoc];omega,o⟩
    exact ⟨0,n,by simp,g⟩

theorem cuenta {j e v : Nat} (w : Valor j e v) : Cuenta j (3+2*e) := by
  have a (i : Fin (3+2*e)) : ∃ l, Ficha l j (i.val/2) (i.val%2) :=
    construir w (by omega) (by omega)
  let f := fun i => Classical.choose (a i)
  have h (i : Fin (3+2*e)) : Ficha (f i) j (i.val/2) (i.val%2) :=
    Classical.choose_spec (a i)
  refine ⟨f,?_,fun l => ?_⟩
  · intro i k g
    have t := h i
    rw [g] at t
    have y := parametros t (h k)
    exact Fin.ext (by omega)
  rw [caracterizacion]
  constructor
  · rintro ⟨r,b,z⟩
    have t := limite z w
    let i : Fin (3+2*e) := ⟨2*r+b,by omega⟩
    have u := h i
    rw [show i.val/2=r by unfold i;dsimp;omega,show i.val%2=b by unfold i;dsimp;omega] at u
    exact ⟨i,mismoOrigen u z⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,_,h i⟩

theorem todos (j : Nat) : ∃ e v, Valor j e v ∧ Cuenta j (3+2*e) := by
  obtain ⟨e,v,w⟩ := factor (4*j+1) (by omega)
  exact ⟨e,v,w,cuenta w⟩

theorem derecha {m e v : Nat} (w : Valor m e v) : Cuenta (9*m+2) (7+2*e) := by
  have y : Valor (9*m+2) (e+2) v := by
    refine ⟨?_,w.2⟩
    rw [Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
    have := w.1
    omega
  rw [show 7+2*e=3+2*(e+2) by omega]
  exact cuenta y

#print axioms cuenta
#print axioms todos
#print axioms derecha
end CuentaRegreso
