import Reinicios

/- Los datos propuestos se cotejan mediante el atajo, sin interpretar
   la táctica de selección ni la política de signos y pesos. -/
namespace HormigasMuestra
open Salidas Reinicios
set_option exponentiation.threshold 2048

def base (r t : Nat) := r+589824*t
def punto (r t u : Nat) := base r t+2^389*(9*u)

def vale (f : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (r,t,n,u,v):=f
  let x:=punto r t u
  decide (1<base r t ∧ n≤155 ∧ u<2^n ∧ v<2^n ∧ 3^14*v%2^n=u ∧
    iterar (389+n) x=iterar (389+n) (x-1) ∧ peso (389+n) x=peso (389+n) (x-1))

def Bueno (l x : Nat) : Prop :=
  1<x ∧ iterar l x=iterar l (x-1) ∧ peso l x=peso l (x-1)

theorem crecer {x j : Nat} (h : Bueno j x) (b : Nat) : Bueno j (x+2^j*b) := by
  unfold Bueno at *
  rw [show x+2^j*b-1=x-1+2^j*b by omega,
      (alzar j x b).1,(alzar j (x-1) b).1,(alzar j x b).2,(alzar j (x-1) b).2,h.2.1,h.2.2]
  exact ⟨by omega,rfl,rfl⟩

theorem censo {r t n u v : Nat} (h : vale (r,t,n,u,v)=true) :
    n≤155 ∧ u<2^n ∧ v<2^n ∧
    ∀ q, Bueno (389+n) (punto r t (u+2^n*q)) ∧
      Bueno (389+n) (punto r t (3^14*(v+2^n*q))) := by
  simp only [vale,decide_eq_true_eq] at h
  obtain ⟨p,a,b,c,m,e,g⟩:=h
  have he : Bueno (389+n) (punto r t u) := ⟨by unfold punto; omega,e,g⟩
  have t1 (q : Nat) : Bueno (389+n) (punto r t (u+2^n*q)) := by
    have z:=crecer he (9*q)
    rw [Nat.pow_add, Nat.mul_assoc (2^389)] at z
    unfold punto at *
    rwa [Nat.mul_add 9,Nat.mul_left_comm 9 (2^n),Nat.mul_add,←Nat.add_assoc]
  refine ⟨a,b,c,fun q => ⟨t1 q,?_⟩⟩
  have eq : 3^14*(v+2^n*q)=u+2^n*(3^14*v/2^n+3^14*q) := by
    rw [Nat.mul_add,Nat.mul_add (2^n),Nat.mul_left_comm (3^14) (2^n),←Nat.add_assoc,
        ←m,Nat.mod_add_div]
  rw [eq]
  exact t1 _

#print axioms censo
end HormigasMuestra
