/- Los sitios de una terna en el mismo corte, con el exponente que
   corresponde a cada lado. -/
import CriterioLados
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3500000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem lados {n s q x h l c : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (r : iterar 16 n+1=2^s*q) (o : q%2=1) (a : x+1=3^s*q)
    (hh : 0<h) (hs : 4*(h-peso h x)+22≤s)
    (b : c=1 ∨ c=2) (z : iterar h x=3*l+c) :
    let H := 16+s+h
    let P := peso 16 n+2+s+peso h x
    (Listo n H (P-1) l ↔ VisitaNivel n s q h (peso h x) l) ∧
    (Listo n H (P+1) (3*iterar h x+c) ↔
       VisitaNivel n s q h (peso h x+2) (3*iterar h x+c)) := by
  have t : x%2=0 := by
    have e := congrArg (fun y => y%2) a
    rw [Nat.mul_mod,imparTres,o] at e
    omega
  have u := primeraPar t hh
  have f := datosSuma h x
  rw [a,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm (peso h x) s] at f
  have g : 3^(s+peso h x)*q=3*(3^(s-1+peso h x)*q) := by
    rw [show s+peso h x=s-1+peso h x+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  have k : 3^(s-1+(peso h x+2))*q=3*(3^(s+peso h x)*q) := by
    rw [show s-1+(peso h x+2)=s+peso h x+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  have x1 : 2^h*(iterar h x+1) ≤ 3*(2^h*(l+1)) ∧
      3*(2^h*(l+1)) ≤ 2^h*(iterar h x+1)+2^h := by
    rw [Nat.mul_left_comm 3,←Nat.mul_succ]
    exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩
  have x2 : 2^h*(3*iterar h x+c+1) ≤ 3*(2^h*(iterar h x+1)) ∧
      3*(2^h*(iterar h x+1)) ≤ 2^h*(3*iterar h x+c+1)+2^h := by
    rw [Nat.mul_left_comm 3,←Nat.mul_succ]
    exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩
  have v := Nat.two_pow_pos h
  dsimp only
  constructor
  · rw [show peso 16 n+2+s+peso h x-1=peso 16 n+2+(s-1)+peso h x by omega]
    exact criterioLado p r o (by omega) (by constructor <;> omega)
  · rw [show peso 16 n+2+s+peso h x+1=peso 16 n+2+(s-1)+(peso h x+2) by omega]
    exact criterioLado p r o (by omega) (by constructor <;> omega)

#print axioms lados
end RamaImpar
