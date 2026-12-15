/- El corte con un solo impar se reduce al chequeo existente de
   dos impares, conservando las dos visitas al levantar el índice. -/
import RamaFinal
import TestigoProgresion
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2800000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

def SinDos (n h : Nat) :=
  ¬Listo n h (peso h n+2) (iterar h n) ∧
  ¬Listo n h (peso h n+2+1) (3*iterar h n+2)

theorem sinPorCierre {n h : Nat}
    (v : Cerrada n h (peso h n+2) (iterar h n)) : SinDos n h := by
  constructor
  · rintro ⟨m,j,_,l,a⟩
    have := (v.1 _ _ a).1
    omega
  · rintro ⟨m,j,_,_,a⟩
    exact v.2 m j a

theorem antesImpar {n h : Nat} (l : iterar h n%2=1)
    (a : SinDos n (h+1)) : SinDos n h := by
  unfold SinDos at a
  rw [(ultimo h n).1,(ultimo h n).2,l,
      show peso h n+1+2=peso h n+2+1 by omega] at a
  have f : ∀ x, x%2=1 → 3*x+1=2*T x := by
    intro x u; rcases marcha x with ⟨_,_⟩|⟨_,e⟩ <;> omega
  constructor
  · intro v
    have q := sigueListo v 1
    rw [show peso 1 (iterar h n)=1 by simp [peso,l],
        show iterar 1 (iterar h n)=T (iterar h n) by simp [iterar]] at q
    exact a.1 q
  · intro v
    have q := sigueListo v 1
    have x := f _ l
    have b : (3*iterar h n+2)%2=1 := by omega
    have y := f _ b
    rw [show peso 1 (3*iterar h n+2)=1 by simp [peso,b],
        show iterar 1 (3*iterar h n+2)=T (3*iterar h n+2) by simp [iterar],
        show T (3*iterar h n+2)=3*T (iterar h n)+2 by omega] at q
    exact a.2 q

theorem bajaDos {n h t : Nat} (a : SinDos (n+9*2^h*t) h) : SinDos n h := by
  unfold SinDos at a
  rw [(alzarNueve h n t).1,(alzarNueve h n t).2] at a
  constructor
  · exact fun v => a.1 (subeListo v t)
  · intro v
    have g := subeListo v t
    rw [Nat.pow_succ',Nat.mul_assoc 3,
        show 3*iterar h n+2+3*(3^(peso h n+2)*t)=3*(iterar h n+3^(peso h n+2)*t)+2 by omega] at g
    exact a.2 g

theorem antesBloque {n s q : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (u : 1≤s) (x : iterar 16 n+1=2^s*q) : SinDos n (16+s) := by
  by_cases l : 2≤s
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [←Nat.add_assoc]
    exact sinPorCierre (cerradaRatón p ⟨q,x⟩)
  rw [show s=1 by omega] at x ⊢
  obtain ⟨t,b,a⟩ := ajustar q 0 (3^(peso 16 n+2)) 1 (imparTres _)
  let z := n+9*2^17*t
  have h : z%589824 ∈ QuinceMenos.pendientes := by
    rwa [show z%589824=n%589824 by unfold z; omega]
  have d : 2^(2+0) ∣ iterar 16 z+1 := by
    refine ⟨b,?_⟩
    rw [show z=n+9*2^16*(2*t) by unfold z; omega,(alzarNueve 16 n _).1,Nat.mul_left_comm _ 2 t]
    omega
  have v := sinPorCierre (cerradaRatón h d)
  have g := (racha _ _).mpr d 1 (by decide)
  rw [←Salidas.sumar] at g
  exact bajaDos (t:=t) (antesImpar g v)

#print axioms antesBloque
end RamaImpar
