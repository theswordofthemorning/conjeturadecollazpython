/- El índice de origen de cualquier tramo largo se restringe por su
   peso ajustado. Se aplica también a cada sufijo de una cadena. -/
import EnlaceInterior
namespace RangoOcho
open Salidas TresUnos FranjaEnlace

theorem reducir {a b k m e f j r : Nat} (x : Lado k a e) (y : Lado m b f)
    (p : peso j a+e=r+f) (t : iterar j a=b) (l : j≤400)
    (v : 3^r<2^j) (u : 1048576≤m) :
    48898*2^j*m < 49152*3^r*(k+1) ∧ 3^r*k < 2^j*(m+1) := by
  have piso := PisoEnlace.piso (a:=a) (j:=j)
    (by rw [t]; unfold Lado at y; omega) (by rw [t]; unfold Lado at y; omega)
  have d := MagnitudEnlace.cota piso
  have s := EntradaDirecta.techo j a
  rw [t] at d s
  have h : r≤252 := by
    have := Nat.pow_le_pow_right (show 0<2 by decide) l
    by_cases z : 253≤r
    · have := Nat.pow_le_pow_right (show 0<3 by decide) z
      omega
    omega
  have sf : f≤2 := by unfold Lado at y; omega
  have e1 : 48898≤49152-peso j a := by omega
  have z : 9*3^e*k≤a+1 ∧ a<9*3^e*(k+1) := by
    rcases x with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have w : 9*3^f*m≤b ∧ b+1<9*3^f*(m+1) := by
    rcases y with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have eq : 3^(peso j a)*3^e=3^r*3^f := by rw [← Nat.pow_add,p,Nat.pow_add]
  constructor
  · have q := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.mul_le_mul_left (2^j) (Nat.mul_le_mul e1 w.1)) d)
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left z.2
        (Nat.pow_pos (by decide))) (by decide))
    have a1 : 2^j*(48898*(9*3^f*m))=(48898*2^j*m)*(9*3^f) := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have a2 : 49152*(3^(peso j a)*(9*3^e*(k+1)))=(49152*3^r*(k+1))*(9*3^f) := by
      calc
        _ = (49152*(k+1)*9)*(3^(peso j a)*3^e) := by
          simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ = _ := by rw [eq]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [a1,a2] at q
    exact Nat.lt_of_mul_lt_mul_right q
  have q := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ z.1) s)
    (Nat.mul_lt_mul_of_pos_left w.2 (Nat.pow_pos (by decide)))
  have a1 : 3^(peso j a)*(9*3^e*k)=(3^r*k)*(9*3^f) := by
    calc
      _ = (9*k)*(3^(peso j a)*3^e) := by
        simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ = _ := by rw [eq]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have a2 : 2^j*(9*3^f*(m+1))=(2^j*(m+1))*(9*3^f) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [a1,a2] at q
  exact Nat.lt_of_mul_lt_mul_right q

def umbral (h j r : Nat) := 48898*2^(h+j)/(49152*3^r)

theorem minimo {a b h k m e f j r : Nat} (x : Lado k a e) (y : Lado m b f)
    (p : peso j a+e=r+f) (t : iterar j a=b) (l : j≤400)
    (v : 3^r<2^j) (g : 20≤h) (u : 2^h≤m) : umbral h j r≤k := by
  have w : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) g
  have c := (reducir x y p t l v (by omega)).1
  have d := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ u) c
  unfold umbral
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))),
    Nat.add_comm h j,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (k+1)]
  exact d

#print axioms reducir
#print axioms minimo
end RangoOcho
