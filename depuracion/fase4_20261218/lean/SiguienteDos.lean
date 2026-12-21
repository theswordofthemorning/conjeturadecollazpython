import EntregaDos
import InicioHuella

/- Si no hubo cita en el sitio anterior, el visitante de k impares
   llega por primera vez del lado de x. La cota b expresa el tamaño
   relativo deseado y la comparación final usa sólo enteros. -/
namespace FinalDos
open Salidas Reinicios HuellaPar
variable {x j k b d a m i : ℕ}

theorem previo (p : ¬cita x x j) (t : i≤j) : ¬cita x x i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le t
  rintro ⟨y,D,r,g,u⟩
  exact p ⟨y,D+l,r,g,by rw [sumar D l,sumar i l,u]⟩

theorem primero_en_siguiente (hx : 0<x) (hk : 1≤k) (hb : 1≤b)
    (r : 2*3^k ∣ iterar j x+2)
    (t : 2^k*(iterar j x+2)*b < 2*3^k*x)
    (u : x ≤ iterar (j+1) x) (p : ¬cita x x j) :
    (∃ y>0, y*b<x ∧ 2^k ∣ y+1 ∧ iterar k y=iterar (j+1) x) ∧
    (cita x x (j+1) ∧ ∀ i<j+1, ¬cita x x i) ∧
    ∀ i≤j+1, x ≤ iterar i x := by
  obtain ⟨_,y,h,e,g,l⟩ := llegada hk r
  have s : (y+1)*b<x := by
    rw [←l,mul_assoc (2*3^k)] at t
    exact Nat.lt_of_mul_lt_mul_left t
  have c := Nat.le_mul_of_pos_right (y+1) hb
  have w : y*b<x := by rw [add_mul,one_mul] at s;omega
  change iterar k y = iterar 1 (iterar j x) at g
  rw [←sumar j 1 x] at g
  refine ⟨⟨y,h,w,e,g⟩,⟨⟨y,k,h,by omega,g⟩,fun i f => previo p (by omega)⟩,?_⟩
  intro i he
  rcases he.eq_or_lt with v|v
  · rwa [v]
  · by_contra! z
    exact previo p (by omega : i≤j) ⟨_,0,BasesPadres.positivo i x hx,z,rfl⟩

theorem fuerza (hx : 0<x) (hk : 1≤k) (hb : 1≤b)
    (f : llega k d m) (r : remate a d m (iterar i x))
    (t : 2^k*(iterar (i+(a+d)) x+2)*b < 2*3^k*x)
    (u : x ≤ iterar (i+(a+d)+1) x) (p : ¬cita x x (i+(a+d))) :
    (∃ y>0, y*b<x ∧ 2^k ∣ y+1 ∧ iterar k y=iterar (i+(a+d)+1) x) ∧
    (cita x x (i+(a+d)+1) ∧ ∀ j < i+(a+d)+1, ¬cita x x j) ∧
    ∀ j ≤ i+(a+d)+1, x ≤ iterar j x := by
  have l := (final_par f r).2
  rw [←sumar] at l
  exact primero_en_siguiente hx hk hb l t u p

#print axioms previo
#print axioms primero_en_siguiente
#print axioms fuerza
end FinalDos
