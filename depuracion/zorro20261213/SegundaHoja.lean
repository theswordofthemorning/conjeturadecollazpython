/- Certificados locales del encuentro en la segunda hoja. -/
namespace SegundaHoja

-- Codificación z+1 por el numerador sobre 2^i.
def siguiente (q b : Nat) (impar : Bool) := if impar then 3*q else q+b

theorem maximo (q b c : Nat) (paridad : Bool)
    (a : q ≤ c) (f : b < 2*c) :
    siguiente q b paridad ≤ 3*c ∧
      (siguiente q b paridad = 3*c → q=c ∧ paridad=true) := by
  cases paridad <;> simp [siguiente] <;> omega

theorem final (p q c b : Nat) (u v : Bool)
    (a : p≤c) (g : q≤3*c) (h : 0<b) (r : b%3≠0) (m : c%3=0)
    (x : siguiente p b u=q) (y : siguiente q (2*b) v=3*c+3*b) :
    v=true ∧ u=false ∧ p=c := by
  cases u <;> cases v <;> simp [siguiente] at * <;> omega

theorem inicial (b : Bool) : siguiente 1 2 b = 3 := by
  cases b <;> rfl

theorem inversa (z w : Int) (g : z ≠ -1)
    (h : w=2*z ∨ 3*w=2*z-1) :
    w ≠ -1 ∧ -3*(if z+1 < 0 then -(z+1) else z+1) ≤ w+1 ∧
      w+1 ≤ 3*(if z+1 < 0 then -(z+1) else z+1) := by
  split <;> omega

theorem reserva (R B n I e K : Nat) (b : 2≤B) (t : 24*B+103≤R)
    (h : 7*n < 10*(B+4)) (i : I≤R+2*B+1+2*n)
    (f : R+B+e≤I+5) (k : K=min I (R+B+2)) :
    let U := 16*B+76
    let D := B+3
    D+R-U ≤ K ∧ D+R-U ≤ I ∧
    3*(B+3)+4*e < K-D ∧ 4*e ≤ K-(D+R-U) ∧
    I-(D+R-U)+5 < R := by
  dsimp
  omega

theorem segundaReserva (R B I e : Nat) (t : 24*B+103≤R)
    (i : R+B+2≤I) (f : e≤B+1) :
    4*e ≤ min I (R+B+2)-(B+3+R-(4*B+5)) := by omega

theorem periodo (B E : Nat) (g : 25*B+102≤E) :
    let R := E+1-B
    24*B+103≤R ∧ R+B+3=E+4 := by
  dsimp
  omega

theorem potencias : 3*2^3 < 3^3 ∧ 9*2^4 < 2*3^4 ∧ 6*2^5 < 3^5 ∧
    4^10*2^7 > 3^17 := by decide

#print axioms maximo
#print axioms final
#print axioms inicial
#print axioms inversa
#print axioms reserva
#print axioms segundaReserva
#print axioms periodo
#print axioms potencias
end SegundaHoja
