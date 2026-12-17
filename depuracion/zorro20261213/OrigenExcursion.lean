/- Elección de las fuentes cerradas. Las visitas comunes forman una
   progresión de paso impar al variar u en un intervalo de 2^l enteros. -/
import RetornoExcursion
import FamiliaTecho
namespace OrigenExcursion
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal MinimosTecho
open FamiliaTecho VisitaTerminal PalabrasExcursion
def r (k : Nat) := 2*k+3
def limite (k l : Nat) := 24*2^(r k)*2^l
def alto (k l : Nat) := 8*3^(r k)*2^l
def fuente (k l u : Nat) := origen k (2^l+u)
def paso (k : Nat) := 9*3^(r k)
def base (k l : Nat) := paso k*2^l+(3*3^(r k)-1)/4

variable {k l u v n m : Nat}

theorem impar (k : Nat) : paso k%2=1 := by
  unfold paso
  rw [Nat.mul_mod,Nat.pow_mod]
  simp

theorem tope (k l : Nat) : limite k l≤alto k l := by
  have b := Nat.pow_le_pow_left (by decide : 2≤3) (2*k)
  unfold limite alto r
  apply Nat.mul_le_mul_right
  rw [Nat.pow_add,Nat.pow_add 3]
  omega

theorem acotada (g : u<2^l) (k : Nat) : fuente k l u≤limite k l := by
  have a := masUno k (2^l+u)
  have b := Nat.mul_le_mul_left (2^(2*k+3)) (by omega : 12*(2^l+u)+1≤24*2^l)
  unfold limite fuente r
  rw [Nat.mul_assoc,Nat.mul_left_comm]
  omega

theorem valorF (k l u : Nat) :
    FinImpar (fuente k l u) (3^(r k)*(12*(2^l+u)+1)) :=
  ⟨r k,_,masUno k (2^l+u),by omega,rfl⟩

theorem supera (k l u : Nat) : Cerrada (alto k l) (fuente k l u) := by
  obtain ⟨n,f,_⟩ := separa k (2^l+u)
  have e := unico (valorF k l u) (valor f).1
  have a := Nat.pow_le_pow_right (by decide : 0<3) (by unfold r; omega : 3≤r k)
  rw [Nat.mul_add,Nat.mul_left_comm (3^(r k)) 12,Nat.mul_add] at e
  unfold alto
  rw [Nat.mul_assoc]
  exact ⟨n,f,by omega⟩

theorem llegada (p : Red (alto k l) (fuente k l u) m) :
    ∃ i, iterar i m=base k l+paso k*u := by
  obtain ⟨n,f,q⟩ := supera k l u
  obtain ⟨i,a⟩ := comun f q p
  have e := unico (valorF k l u) (valor f).1
  rw [Nat.mul_add,Nat.mul_left_comm (3^(r k)) 12,Nat.mul_add] at e
  refine ⟨i,?_⟩
  unfold base paso
  rw [Nat.mul_assoc,Nat.mul_assoc 9 _ u]
  omega

theorem bajo (g : u<2^l) (k : Nat) : base k l+paso k*u<18*3^(r k)*2^l := by
  have a := Nat.mul_le_mul_left (3^(r k)) (by omega : u+1≤2^l)
  rw [Nat.mul_add,Nat.mul_one] at a
  have b := Nat.pow_pos (n:=r k) (by decide : 0<3)
  unfold base paso
  rw [Nat.mul_assoc,Nat.mul_assoc 9 _ u,Nat.mul_assoc 18]
  omega

theorem distintos (p : fuente k l u=fuente k l v) : u=v := by
  rcases Nat.lt_trichotomy u v with a|a|a
  · exact False.elim ((Nat.ne_of_lt (orden (by omega : 2^l+u<2^l+v) k)) p)
  · exact a
  exact False.elim ((Nat.ne_of_lt (orden (by omega : 2^l+v<2^l+u) k)) p.symm)

end OrigenExcursion
#print axioms OrigenExcursion.supera
#print axioms OrigenExcursion.llegada
#print axioms OrigenExcursion.bajo
