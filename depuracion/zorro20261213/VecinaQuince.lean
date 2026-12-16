/- Apoyo en la rama 1839 módulo 32768 desde la primera fecha de y. -/
import CatorceDoble
namespace VecinaQuince
open Salidas VecinasPrefijo HuellaPrefijo

theorem rama (t b : Nat) (a : Desde (118098*t+6629) b) :
    Desde (iterar 1 (81*(32768*t+1839)+20)) b := by
  have e : iterar 1 (81*(32768*t+1839)+20)=3981312*t+223469 := by
    change T _=_
    unfold T; split <;> omega
  have d : Baja (3981312*t+223469) (2985984*t+167602) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have f : Baja (2985984*t+167602) (1492992*t+83801) := Or.inl ⟨by omega,by omega⟩
  have g : Baja (1492992*t+83801) (1119744*t+62851) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have m : FinImpar (1119744*t+62851) (9*(279936*t+15713)) :=
    ⟨2,279936*t+15713,by omega,by omega,rfl⟩
  have h : Baja (1119744*t+62851) (559872*t+31425) :=
    Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,_,m,by omega⟩))
  have i : Baja (559872*t+31425) (419904*t+23569) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have j : Baja (419904*t+23569) (314928*t+17677) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have l : Baja (314928*t+17677) (236196*t+13258) :=
    Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have n : Baja (236196*t+13258) (118098*t+6629) := Or.inl ⟨by omega,by omega⟩
  rw [e]
  exact bajar d (bajar f (bajar g (bajar h (bajar i (bajar j (bajar l (bajar n a)))))))

theorem apoyo {k H : Nat} (r : k%32768=1839) (l : 1≤H) :
    Apoyada k H (81*k+20) := by
  let t := k/32768
  have h : k=32768*t+1839 := by unfold t; omega
  rw [h]
  obtain ⟨b,p,u,v⟩ := anterior (z:=118098*t+6629) (by omega)
  exact ⟨b/9,b,by omega,Or.inl (by omega),b,⟨1,l,rama t b p⟩,0,by omega,base _⟩

#print axioms rama
#print axioms apoyo
end VecinaQuince
