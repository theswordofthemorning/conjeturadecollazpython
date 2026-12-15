/- Acotar el término constante usando los prefijos de ambas trayectorias.
   El primer impar del menor requiere una unidad adicional. -/
import SerieExtrema
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
attribute [local irreducible] iterar peso T

theorem exceso {x C r h : Nat} (p : C≤8+r)
    (g : ∀ i, 0<i → i<h → C*2^i≤8*3^peso i x) :
    3*(C*(2^h*iterar h x)) ≤ 3^peso h x*(3*(C*x)+8*peso h x+r*min h 1) := by
  induction h with
  | zero => simp [iterar,peso]
  | succ h ih =>
    have b := ih (fun i a l => g i a (by omega))
    rw [(ultimo h x).1,(ultimo h x).2,Nat.pow_succ 2 h,Nat.mul_assoc (2^h)]
    rcases marcha (iterar h x) with ⟨a,d⟩|⟨a,d⟩
    · rw [a,←d,Nat.add_zero]
      apply Nat.le_trans b
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    · rw [a,←d,Nat.mul_add (2^h),Nat.mul_one,Nat.mul_left_comm (2^h) 3,
          Nat.mul_add C,Nat.mul_left_comm C 3,Nat.pow_succ 3 (peso h x)]
      by_cases z : h=0
      · subst h
        simp only [iterar,peso,Nat.pow_zero,Nat.one_mul]
        rw [show min 1 1=1 by decide,Nat.mul_one]
        omega
      have c := g h (by omega) (by omega)
      rw [show min h 1=1 by omega,Nat.mul_one] at b
      rw [show min (h+1) 1=1 by omega,Nat.mul_one,
          show 3*(C*x)+8*(peso h x+1)+r=3*(C*x)+8*peso h x+r+8 by omega,
          Nat.mul_comm (3^peso h x) 3,Nat.mul_assoc 3,
          Nat.mul_add (3^peso h x),Nat.mul_comm (3^peso h x) 8]
      omega

theorem limites {n m H : Nat} (v : Serie n m H) :
    27*m ≤ 24*n+8*peso H n ∧ 24*n ≤ 27*m+8*peso H n+17 := by
  have t : Forzada n m H := by simpa using v 0
  have a := t.2.2.2.2.1
  have e := Tardia.exponente a rfl
  have b := exceso (x:=n) (C:=8) (r:=0) (h:=H) (by decide)
    (fun i _ g => Nat.mul_le_mul_left _ (pesoOrigen v (Nat.le_of_lt g)))
  have c := exceso (x:=m) (C:=9) (r:=1) (h:=H+3) (by decide)
    (fun i p g => pesoMenor v p (Nat.le_of_lt g))
  have u := Vigentes.pendiente H n
  have w := Vigentes.pendiente (H+3) m
  rw [←e,Nat.pow_add 3 (peso H n) 2,Nat.pow_add 2 H 3,a.1,
      Nat.mul_right_comm (2^H) (2^3),Nat.mul_right_comm (3^peso H n) (3^2)] at w
  rw [←e,Nat.pow_add 3 (peso H n) 2,Nat.pow_add 2 H 3,a.1,
      Nat.mul_right_comm (2^H) (2^3),Nat.mul_comm (3^peso H n) (3^2),Nat.mul_assoc (3^2),
      show min (H+3) 1=1 by omega,show 3*(9*m)+8*(peso H n+2)+1*1=27*m+8*peso H n+17 by omega,
      Nat.mul_add (3^peso H n),Nat.mul_add (3^peso H n),Nat.mul_left_comm (3^peso H n) 27] at c
  rw [Nat.zero_mul,Nat.add_zero,Nat.mul_add (3^peso H n),Nat.mul_left_comm (3^peso H n) 3,
      Nat.mul_left_comm (3^peso H n) 8] at b
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide) : 0<3^peso H n)
    rw [Nat.mul_add,Nat.mul_left_comm _ 27,Nat.mul_left_comm _ 24]
    omega
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide) : 0<3^peso H n)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 27,Nat.mul_left_comm _ 24]
    omega

#print axioms exceso
#print axioms limites
end RamaImpar.Extremos
