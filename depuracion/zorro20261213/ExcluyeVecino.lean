/- Lectura de las exclusiones con una, dos o tres entradas impares.
   Desde cuatro, basta el residuo 79 módulo 81. -/
import UnMenos
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3200000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem menorVecino {g v m j y : Nat} (a : Alcanza (16+g) (v+g+2) y m j) :
    j≤peso j m+(17-v) := by
  have c := a.2.2
  have u := cabe (m:=0) (j:=j) (i:=0) (p:=v+g+2-peso j m) (h:=16+g)
    (by simp [peso]) (by simpa [peso] using c)
  omega

theorem usaCorto {g w x m j b : Nat} (c : vecinoCorto x w g=true)
    (z : 2^g*(iterar j m+2)=3^g*(x+1+3^w*b))
    (a : Alcanza (16+g) (w+g+2) (iterar j m) m j) : False := by
  unfold vecinoCorto at c
  dsimp only at c
  rw [Bool.and_eq_true,beq_iff_eq] at c
  let M := 3^(w+g)
  let y := (3^g*(x+1)*((M+1)/2)^g+M-2)%M
  have f : (2^g*iterar j m+2*2^g)%M=(2^g*y+2*2^g)%M := by
    rw [c.1,Nat.mul_comm 2 (2^g),←Nat.mul_add,z,Nat.mul_add (3^g),
        ←Nat.mul_assoc (3^g) (3^w),←Nat.pow_add,Nat.add_comm g w]
    exact Nat.add_mul_mod_self_left _ _ _
  have q := Nat.mod_add_div (iterar j m) M
  have d : Nat.Coprime M (2^g) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have v : y%M=y := Nat.mod_mod _ _
  rw [cancelaModulo d f,v] at q
  exact secoCorrecto c.2 q.symm (menorVecino a)
    (alturaDerecha a.2.1 a.2.2 (by omega) (by omega))

theorem usaLargo {g w m j q : Nat} (l : 4≤g) (b : 11≤w)
    (z : iterar j m+2=3^g*q)
    (a : Alcanza (16+g) (w+g+2) (iterar j m) m j) : False := by
  obtain ⟨t,h⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 l)
    (show 3^g ∣ iterar j m+2 from ⟨_,z⟩)
  exact secoCorrecto (m:=m) (j:=j) (t:=t-1) vecinoLargo (by omega)
    (by have := menorVecino a; omega)
    (alturaDerecha a.2.1 a.2.2 (by omega) (by omega))

theorem excluyeVecino {g n m j q : Nat} (c : tresVecinos (n%589824)=true)
    (b : 11≤peso 16 n) (l : 0<g)
    (x : iterar 16 n+1=2^g*q)
    (z : iterar j m+2=3^g*q)
    (a : Alcanza (16+g) (peso 16 n+g+2) (iterar j m) m j) : False := by
  by_cases u : 4≤g
  · exact usaLargo u b z a
  unfold tresVecinos at c
  dsimp only at c
  rw [Bool.and_eq_true,Bool.and_eq_true] at c
  have f := alzarNueve 16 (n%589824) (n/589824)
  rw [show 9*2^16=589824 by decide,Nat.mod_add_div] at f
  have d : vecinoCorto (iterar 16 (n%589824)) (peso 16 (n%589824)) g=true := by
    rcases show g=1 ∨ g=2 ∨ g=3 by omega with rfl|rfl|rfl
    · exact c.1.1
    · exact c.1.2
    · exact c.2
  rw [f.2] at a
  apply usaCorto (b:=3^2*(n/589824)) d _ a
  rw [z,Nat.mul_left_comm,←x,f.1,Nat.pow_add,Nat.mul_assoc,
      Nat.add_right_comm (iterar 16 (n%589824))]

#print axioms usaCorto
#print axioms usaLargo
#print axioms excluyeVecino
end RamaImpar.Dos
