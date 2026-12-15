/- La posición dentro del bloque fija la expresión aumentada,
   la última entrada y las dos escalas de cada derecho. -/
import PosicionBloque
import CuentaBloque
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2900000
attribute [local irreducible] iterar peso T

theorem marcaBloque {x E i : Nat} (a : i<4)
    (r : 2^(4*(E+1)) ∣ 11*(x+1)+27) :
    peso (4*E+i+1) x=3*E+i ∧
    2^(4*E+i+1)*(11*(iterar (4*E+i+1) x+1)+marca i)=3^(3*E+i)*(11*(x+1)+27) ∧
    (iterar (4*E+i) x%2=0 ↔ i=0) := by
  obtain ⟨b,u⟩ := r
  rw [Nat.mul_add 4,Nat.pow_add,Nat.mul_assoc] at u
  have q := bloquesSalida u
  have f : 11*(iterar (4*E) x+1)+27=16*(3^(3*E)*b) := by
    rw [q.2,show (2:Nat)^(4*1)=16 by decide]; ac_rfl
  obtain ⟨p,d,l,rfl,v⟩ := posicionMarcada f a
  rw [Nat.add_assoc (4*E),sumaPesos,q.1,p,Salidas.sumar]
  refine ⟨rfl,?_,?_⟩
  · rw [Nat.pow_add 2 (4*E),Nat.mul_assoc,v,q.2,u,Nat.pow_add 3 (3*E)]
    ac_rfl
  · cases i with
    | zero => simp only [Nat.add_zero,iff_true]; exact (bloqueSalida f).1
    | succ i =>
      have g := (posicionMarcada f (show i<4 by omega)).1
      rw [(ultimo (i+1) _).2,g] at p
      rw [Salidas.sumar]
      omega

theorem marcaDerecha {x s q E i a y : Nat} (l : a=1 ∨ a=2) (b : i<4)
    (r : 2^(4*(E+1)) ∣ 11*(x+1)+27) (f : x+1=3^s*q)
    (u : y=3*iterar (4*E+i+1) x+a) :
    2^(4*E+i+1)*11*y+2^(4*E+i+1)*(3*marca i+11*(3-a))=
      3^(3*E+i+1)*(11*(3^s*q)+27) := by
  have v := (marcaBloque b r).2.1
  rw [f] at v
  rw [Nat.pow_succ' (m:=3),Nat.mul_assoc 3 (3^(3*E+i)),←v,Nat.mul_left_comm 3,
      Nat.mul_assoc _ 11,←Nat.mul_add]
  exact congrArg (fun z=>2^(4*E+i+1)*z) (by omega)

theorem alturaDerecha {j m h p v b : Nat} (w : peso j m≤p)
    (c : 2^j*3^(p-peso j m)≤9*2^h)
    (a : v+2≤p) (l : h≤b+(p-(v+2))) :
    2^j*3^v≤3^(peso j m)*2^b := by
  have t := Nat.mul_le_mul_right (3^peso j m) c
  rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel w] at t
  let g := p-(v+2)
  have u := Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide) l)))
  have d : 2^j*3^v*9*2^g≤2^j*3^p := by
    conv => rhs; rw [show p=v+2+g by unfold g; omega,Nat.pow_add 3 _ g,Nat.pow_add 3 v 2]
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have s1 := Nat.le_trans d u
  rw [Nat.pow_add 2 b,show 9*(2^b*2^(p-(v+2)))*3^peso j m=3^peso j m*2^b*9*2^g by
      unfold g; ac_rfl] at s1
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right s1 (Nat.two_pow_pos _)) (by decide)

#print axioms marcaBloque
#print axioms marcaDerecha
#print axioms alturaDerecha
end RamaImpar
