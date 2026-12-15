/- Gatas y Ratón. Separación de cuatro y cinco pasos en un mismo sitio. -/
import Reinicios
namespace Reinicios.Cinco
open Salidas

theorem cinco (s : Nat) : iterar 5 (32*s+7)=81*s+20 := by
  have e := (alzar 5 7 s).1
  rw [show iterar 5 7=20 by decide, show peso 5 7=4 by decide] at e
  rw [show 32*s+7=7+2^5*s by omega, e]
  omega

theorem cuatro (s : Nat) : iterar 4 (48*s+11)=81*s+20 := by
  have e := (alzar 4 11 (3*s)).1
  rw [show iterar 4 11=20 by decide, show peso 4 11=3 by decide] at e
  rw [show 48*s+11=11+2^4*(3*s) by omega, e]
  omega

set_option maxHeartbeats 1000000 in
theorem minimo {s m j : Nat} (hj : j≤4) (e : iterar j m=81*s+20) :
    48*s+11 ≤ m := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with u|u|u|u|u <;>
    subst j <;> simp only [iterar,T] at e <;> (repeat' split at e) <;> omega

theorem separa {s n : Nat} (a : 32*s+7<n) (b : n≤48*s+11) :
    (∃ m, 0<m ∧ m<n ∧ iterar 5 m=81*s+20) ∧
    (∀ j m, j≤4 → m<n → iterar j m≠81*s+20) := by
  refine ⟨⟨_,by omega,a,cinco s⟩,?_⟩
  intro j m hj hm e
  have := minimo hj e
  omega

theorem prefijo {i r s d : Nat} (e : iterar i r=81*s+20) (p : peso i r=d+4)
    (a : 32*s+7<r) (b : r≤48*s+11)
    (c : 32*3^d≤2^i) (f : 2^i≤48*3^d) (t : Nat) :
    (∃ m, 0<m ∧ m<r+2^i*t ∧ iterar 5 m=iterar i (r+2^i*t)) ∧
    (∀ j m, j≤4 → m<r+2^i*t → iterar j m≠iterar i (r+2^i*t)) := by
  have u := (alzar i r t).1
  rw [e,p,Nat.pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at u
  rw [u,show 81*s+20+3^4*(3^d*t) = 81*(s+3^d*t)+20 by omega]
  have l := Nat.mul_le_mul_right t c
  have g := Nat.mul_le_mul_right t f
  rw [Nat.mul_assoc] at l g
  apply separa <;> omega

theorem origen (t : Nat) :
    (∃ m, 0<m ∧ m<48126971+2^26*t ∧ iterar 5 m=iterar 26 (48126971+2^26*t)) ∧
    (∀ j m, j≤4 → m<48126971+2^26*t → iterar j m≠iterar 26 (48126971+2^26*t)) := by
  exact prefijo (s:=1143365) (d:=13) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) t

#print axioms cinco
#print axioms cuatro
#print axioms minimo
#print axioms separa
#print axioms prefijo
#print axioms origen
end Reinicios.Cinco
