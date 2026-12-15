/- La desigualdad estricta de las pendientes ya obliga a que el
   visitante sea menor en el propio origen. -/
import MargenCuarentaDos
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5500000
attribute [local irreducible] iterar peso T

theorem factor {n h : Nat} (p : 378≤n) (l : h≤42)
    (s : ∀ i, i≤h → n≤iterar i n) :
    26*(2^h*iterar h n) ≤ 27*(3^peso h n*n) := by
  have a := errorSinDescenso s
  have v := cantidad h n
  have c := Nat.mul_le_mul_right (2^h*iterar h n)
    (show 27*peso h n≤3*n by omega)
  rw [Nat.mul_assoc 27] at c
  apply Nat.le_of_mul_le_mul_left _ (show 0<3*n by omega)
  rw [Nat.mul_left_comm _ 26,Nat.mul_left_comm _ 27]
  omega

theorem orden {n h z j : Nat} (p : 378≤n) (l : h≤42)
    (s : ∀ i, i≤h → n≤iterar i n)
    (a : Alcanza h (peso h n+2) (iterar h n) z j)
    (b : 2^j*3^(peso h n+2-peso j z)<9*2^h) : z<n := by
  let E := peso h n+2-peso j z
  have c := Nat.pow_le_pow_left (by decide : 2≤3) E
  have d := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^j) c) b
  rw [←Nat.pow_add] at d
  have q : j+E≤h+3 := by
    apply Nat.le_of_not_gt
    intro no
    have k := Nat.pow_le_pow_right (n:=2) (by decide) (show h+4≤j+E by omega)
    rw [Nat.pow_add] at k
    have := Nat.two_pow_pos h
    omega
  have u := Nat.mul_lt_mul_of_pos_right (distancia l q b) (iterarPos (by omega : 0<n) h)
  have f := factor p l s
  have w := Nat.mul_le_mul_left (3^E) (Vigentes.pendiente j z)
  rw [a.1,←Nat.mul_assoc,←Nat.pow_add, Nat.add_comm E, Nat.add_sub_of_le a.2.1,
      Nat.pow_add 3 (peso h n),Nat.mul_right_comm (3^peso h n) (3^2),
      Nat.mul_left_comm (3^E) (2^j),←Nat.mul_assoc (2^j)] at w
  rw [Nat.mul_assoc 27,Nat.mul_assoc 26,Nat.mul_assoc 9] at u
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso h n)
  omega

theorem recupera {n h z j t : Nat} (p : 378≤n) (l : h≤42)
    (s : ∀ i, i≤h → n≤iterar i n) (b : z<n+9*2^h*t)
    (a : Alcanza h (peso h n+2) (iterar h n+3^(peso h n+2)*t) z j) :
    ∃ m, 0<m ∧ m<n ∧ Alcanza h (peso h n+2) (iterar h n) m j ∧
      z=m+2^j*3^(peso h n+2-peso j m)*t := by
  obtain ⟨m,d,u,v⟩ := origenVisita a.1 a.2.1
  have g : 0<m := by
    apply Nat.lt_of_not_ge
    intro no
    rw [show m=0 by omega,ceroFijo] at d
    have := iterarPos (by omega : 0<n) h
    omega
  rw [←u] at v
  have y : Alcanza h (peso h n+2) (iterar h n) m j :=
    ⟨d,by rw [u]; exact a.2.1,by rw [u]; exact a.2.2⟩
  refine ⟨m,g,?_,y,v⟩
  rcases Nat.eq_or_lt_of_le y.2.2 with e|e
  · rw [e] at v
    omega
  exact orden p l s y e

#print axioms factor
#print axioms orden
#print axioms recupera
end RamaImpar.Extremos
