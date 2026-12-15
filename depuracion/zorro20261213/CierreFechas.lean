/- Qué cerraría una fecha por origen y por qué un plazo por padre falla. -/
import UnaClase
import MesetaUniversal
import Vigentes

namespace RamaImpar.Cierre
open Salidas Reinicios IgualdadIdentitaria
set_option maxHeartbeats 2000000
attribute [local irreducible] iterar peso T

theorem unClasico (n : Nat) : Copa.Llega (IgualdadIdentitaria.paso n) ↔ Copa.Llega n := by
  rcases Nat.mod_two_eq_zero_or_one n with p|p
  · rw [show IgualdadIdentitaria.paso n=T n by simp [IgualdadIdentitaria.paso,T,p]]
    exact Copa.un_paso _
  · rw [paso_impar p,← Copa.un_paso (3*n+1),← Copa.un_paso n]
    rw [show T (3*n+1)=T n by simp [T,p,show (3*n+1)%2=0 by omega]]

theorem ambos (n : Nat) : LlegaA1 n ↔ Copa.Llega n := by
  constructor
  · rintro ⟨i,h⟩
    have e : Copa.Llega (camino i n) ↔ Copa.Llega n := by
      clear h
      induction i with
      | zero => rfl
      | succ i ih => rw [camino_mas_uno,unClasico,ih]
    rw [h] at e
    exact e.mp ⟨0,by rw [iterar]⟩
  · rintro ⟨i,h⟩
    have := QuinceMenos.adelante i n
    rw [h] at this
    exact (llega_a_1_iff n).mpr this

theorem mapas : Collatz ↔ UnaClase.Todas := by
  constructor
  · exact fun h n hn => (ambos n).mp (h n hn)
  · exact fun h n hn => (ambos n).mpr (h n hn)

theorem bajar {n h : Nat} (d : iterar h n<n) : Directa n h := by
  have s : 3^peso h n<2^h := by
    have a := Vigentes.pendiente h n
    have b := Nat.mul_lt_mul_of_pos_left d (Nat.pow_pos (by decide : 0<2) (n:=h))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt a b)
  refine ⟨iterar h n,3^(peso h n+2),0,?_,?_⟩
  · intro t
    have a : 3^(peso h n+2)≤9*2^h := by
      rw [Nat.pow_add,Nat.mul_comm]
      exact Nat.mul_le_mul_left 9 (Nat.le_of_lt s)
    exact Nat.add_lt_add_of_lt_of_le d (Nat.mul_le_mul_right _ a)
  · intro t
    rw [iterar]
    exact (alzarNueve h n t).1.symm

def Pendiente (n : Nat) := 2≤n ∧ n%589824 ∈ QuinceMenos.pendientes

theorem bastaFecha : Collatz ↔ ∀ n, Pendiente n → ∃ h, Directa n h := by
  constructor
  · intro c n p
    obtain ⟨h,e⟩ := mapas.mp c n (by have := p.1; omega)
    exact ⟨h,bajar (by have := p.1; omega)⟩
  · intro c
    apply QuinceMenos.reduccion.mpr
    intro n hn a
    obtain ⟨h,f⟩ := c n ⟨hn,a⟩
    obtain ⟨m,j,pm,l,e,_,_⟩ := (directaListo (by omega : 0<n) h).mp f
    exact ⟨m,pm,l,QuinceMenos.encuentro e.symm⟩

theorem sinPlazo {r : Nat} (a : r%589824 ∈ QuinceMenos.pendientes) (L K : Nat) :
    ∃ n, K<n ∧ Pendiente n ∧ n%589824=r%589824 ∧
      (∃ m, 0<m ∧ m<n ∧ Identicos n m) ∧ ∀ h≤L, ¬Directa n h := by
  obtain ⟨n,_,_,l,p,e,_,_,_,m,f⟩ := espera29 (s:=109) a L K (by decide)
  exact ⟨n,l,⟨by omega,by rw [e]; exact a⟩,e,m,fun h b => f h (by omega)⟩

#print axioms mapas
#print axioms bajar
#print axioms bastaFecha
#print axioms sinPlazo
end RamaImpar.Cierre
