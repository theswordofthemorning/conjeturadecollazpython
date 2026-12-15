/- Tritonas. Dos clases más de exponentes con la misma longitud
   de cola 2k−33 y un empate en 2k+1. -/
import TestigoPotencia
namespace TresMarcas.Ultimo.Potencias
open Salidas Reinicios

def Bloques (L z b w : Nat) :=
  iterar L (3*z+2)=b ∧ Reinicios.peso L (3*z+2)=29 ∧
  iterar 34 z=w+2^(L-34)*b ∧ Reinicios.peso 34 z=30 ∧
  iterar 215 w=1 ∧ Reinicios.peso 215 w=125

theorem aplicar {k L z b w t : Nat} (hk : 124≤k) (h : 34≤L) (u : L≤2*k+1)
    (s : Bloques L z b w) (f : 2^(2*k+1-L)=b+3^30*t)
    (a : 0<z+2^L*t) (d : 3 ∣ z+2^L*t+1) :
    Proporcional k (z+2^L*t) (2*k+1) 30 := by
  obtain ⟨l,p,r,q,g,c⟩ := s
  have iz := alzar L (3*z+2) (3*t)
  rw [l,p,←Nat.mul_assoc (3^29),show 3^29*3=3^30 by decide,←f,
    show 3*z+2+2^L*(3*t)=3*(z+2^L*t)+2 by grind] at iz
  have de := alzar 34 z (2^(L-34)*t)
  have e : w+2^(L-34)*b+3^30*(2^(L-34)*t)=w+2^(2*k-33) := by
    rw [Nat.mul_left_comm (3^30),Nat.add_assoc,←Nat.mul_add,←f,←Nat.pow_add,
      show L-34+(2*k+1-L)=2*k-33 by omega]
  rw [r,q,e,←Nat.mul_assoc (2^34),←Nat.pow_add,Nat.add_sub_of_le h] at de
  have salida : iterar (2*k+1) (3*(z+2^L*t)+2)=1 := by
    rw [show 2*k+1=L+(2*k+1-L) by omega,sumar,iz.1,potencia]
  have menor := piso salida
  have col : iterar (2*k-33) w=1 ∧ Reinicios.peso (2*k-33) w=k+1 := by
    have v := unoDos (2*(k-124))
    rw [show 2*k-33=215+2*(k-124) by omega,sumar,sumaPeso,g,c]
    omega
  have m := alzar (2*k-33) w 1
  rw [Nat.mul_one,Nat.mul_one,col.1,col.2] at m
  refine ⟨a,d,Or.inr ⟨rfl,by omega⟩,Or.inr ⟨salida,?_,?_,?_⟩⟩
  · rw [show 2*k+1=34+(2*k-33) by omega,sumar,de.1,m.1]
  · have par (i : Nat) : Reinicios.peso i (2^i)=0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Nat.pow_succ',Reinicios.peso,Salidas.paso (2^i) (Or.inl rfl),ih]; omega
    rw [show 2*k+1=L+(2*k+1-L) by omega,sumaPeso,iz.1,iz.2,par]
  · rw [show 2*k+1=34+(2*k-33) by omega,sumaPeso,de.1,de.2,m.2]

def M : Nat := 617673396283947

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem datos :
    Bloques 44 6734508720116 78817699004885 100167 ∧
    Bloques 50 491876834607088 89948562667874 105054 := by
  unfold Bloques
  decide +kernel

theorem dos {k : Nat} (hk : 124≤k) (u : 2*k+1-44<2^49)
    (e : residuoEn M 49 (2*k+1-44)=78817699004885) :
    ∃ z, Proporcional k z (2*k+1) 30 := by
  let t := 2^(2*k+1-44)/M
  have v : 2^(2*k+1-44)=78817699004885+M*t := by
    rw [←e,exactoEn (by decide) u]
    exact (Nat.mod_add_div _ _).symm
  unfold M at v
  exact ⟨_,aplicar (t:=3*t) hk (by decide) (by omega) datos.1 (by omega) (by omega) (by omega)⟩

theorem tres {k : Nat} (hk : 124≤k) (u : 2*k+1-50<2^48)
    (e : residuoEn M 48 (2*k+1-50)=295839694762523) :
    ∃ z, Proporcional k z (2*k+1) 30 := by
  let t := 2^(2*k+1-50)/M
  have v : 2^(2*k+1-50)=295839694762523+M*t := by
    rw [←e,exactoEn (by decide) u]
    exact (Nat.mod_add_div _ _).symm
  unfold M at v
  exact ⟨_,aplicar (t:=1+3*t) hk (by decide) (by omega) datos.2 (by omega) (by omega) (by omega)⟩

theorem series (n : Nat) :
    Mejora (316741273583345+411782264189298*n) (2^(316741273583345+411782264189298*n)) ∧
    Mejora (271804844056571+411782264189298*n) (2^(271804844056571+411782264189298*n)) := by
  obtain ⟨z,p⟩ := dos (k:=158370636791672) (by decide) (by decide) (by decide +kernel)
  obtain ⟨y,q⟩ := tres (k:=135902422028285) (by decide) (by decide) (by decide +kernel)
  have a := infinitas p n
  have b := infinitas q n
  rw [show 2*(158370636791672+3^30*n)+1=316741273583345+411782264189298*n by omega] at a
  rw [show 2*(135902422028285+3^30*n)+1=271804844056571+411782264189298*n by omega] at b
  exact ⟨a,b⟩

#print axioms datos
#print axioms aplicar
#print axioms series
end TresMarcas.Ultimo.Potencias
