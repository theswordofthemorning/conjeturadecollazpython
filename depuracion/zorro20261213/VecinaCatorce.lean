/- Desde 16w+13, dos caminos complementarios llegan a 3w+2 o a
   8w+7, que es el primer iterado de 16w+14. -/
import TempranaDoble
namespace VecinaCatorce
open Salidas VecinasPrefijo HuellaPrefijo

theorem mismo {w F : Nat} (h : FinImpar w F) :
    FinImpar (4*w+3) (9*F) ∧ FinImpar (6*w+5) (9*F) := by
  obtain ⟨r,u,e,o,rfl⟩ := h
  constructor
  · exact ⟨r+2,u,by rw [Nat.pow_add,Nat.mul_comm (2^r),Nat.mul_assoc]; omega,
      o,by rw [Nat.pow_add,Nat.mul_comm (3^r) (3^2),Nat.mul_assoc (3^2)]⟩
  exact ⟨r+1,3*u,by rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^r)]; omega,
    by omega,by rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^r)]; omega⟩

theorem via (w : Nat) : Desde (16*w+13) (3*w+2) ∨ Desde (16*w+13) (8*w+7) := by
  obtain ⟨F,p,q⟩ := existe w
  obtain ⟨u,v⟩ := mismo p
  by_cases a : F%4=1
  · have d : Baja (16*w+13) (12*w+10) :=
      Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    have e : Baja (12*w+10) (6*w+5) := Or.inl ⟨by omega,by omega⟩
    have f : Baja (6*w+5) (3*w+2) :=
      Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,9*F,v,by omega⟩))
    exact Or.inl (bajar d (bajar e (bajar f (base _))))
  have h : FinImpar (16*w+13) (3*(8*w+7)) := ⟨1,8*w+7,by omega,by omega,rfl⟩
  have d : Baja (16*w+13) (8*w+6) :=
    Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,_,h,by omega⟩))
  have e : Baja (8*w+6) (4*w+3) := Or.inl ⟨by omega,by omega⟩
  have f : Desde (4*w+3) (8*w+7) :=
    ⟨0,_,.fin _,Or.inr (Or.inr ⟨by omega,_,u,by omega⟩)⟩
  exact Or.inr (bajar d (bajar e f))

theorem rama (t : Nat) :
    ∀ b, Desde (16*(19683*t+2562)+13) b →
     Desde (iterar 3 (81*(16384*t+2133)+20)) b := by
  have e : iterar 3 (81*(16384*t+2133)+20)=1492992*t+194393 := by
    change T (T (T _))=_
    unfold T; repeat' first | omega | split
  have d : Baja (1492992*t+194393) (1119744*t+145795) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have m : FinImpar (1119744*t+145795) (9*(279936*t+36449)) :=
    ⟨2,279936*t+36449,by omega,by omega,rfl⟩
  have f : Baja (1119744*t+145795) (559872*t+72897) :=
    Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,_,m,by omega⟩))
  have g : Baja (559872*t+72897) (419904*t+54673) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have h : Baja (419904*t+54673) (16*(19683*t+2562)+13) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  intro b r
  rw [e]
  exact bajar d (bajar f (bajar g (bajar h r)))

theorem apoyo {k H : Nat} (r : k%16384=2133) (l : 3≤H) :
    Apoyada k H (81*k+20) := by
  let t := k/16384
  have h : k=16384*t+2133 := by unfold t; omega
  rw [h]
  rcases via (19683*t+2562) with a|a
  · refine ⟨6561*t+854,9*(6561*t+854)+2,by omega,Or.inl rfl,_,⟨3,l,rama t _ a⟩,
      0,by omega,?_⟩
    rw [show 3*(19683*t+2562)+2=9*(6561*t+854)+2 by omega]
    exact base _
  refine ⟨3888*t+506,81*(3888*t+506)+20,by omega,Or.inr rfl,_,⟨3,l,rama t _ a⟩,
    1,by omega,?_⟩
  have z : iterar 1 (81*(3888*t+506)+20)=8*(19683*t+2562)+7 := by
    change T _=_
    unfold T; split <;> omega
  rw [z]
  exact base _

#print axioms mismo
#print axioms via
#print axioms rama
#print axioms apoyo
end VecinaCatorce
