/- Veintiocho es el plazo mínimo común cuando el menor da un paso. -/
import FechaDeUnPaso
import FraccionPadres
namespace RamaImpar.VisitaUno
open Salidas Reinicios EnlacePrevio
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

theorem hasta28 {r : Nat} (e : Firme r 16) :
    ∃ d, d≤12 ∧ Posible r 16 d := by
  have a := pesaFirme e
  have b := cantidad 16 r
  have l : 11≤peso 16 r := by
    by_cases c : peso 16 r≤10
    · have := Nat.pow_le_pow_right (by decide : 0<3) c
      omega
    omega
  have p : 0<r := by
    by_cases o : r=0
    · rw [o,show peso 16 0=0 by decide] at l
      omega
    omega
  have g : peso 16 r=11 ∨ peso 16 r=12 ∨ peso 16 r=13 ∨
      peso 16 r=14 ∨ peso 16 r=15 ∨ peso 16 r=16 := by omega
  rcases g with u|u|u|u|u|u
  · refine ⟨3, by decide, (fecha p e (by decide)).mpr ⟨1,?_⟩⟩
    rw [u]
    exact ⟨by decide,by decide,Or.inr (by decide)⟩
  · refine ⟨6, by decide, (fecha p e (by decide)).mpr ⟨2,?_⟩⟩
    rw [u]
    exact ⟨by decide,by decide,Or.inr (by decide)⟩
  · refine ⟨6, by decide, (fecha p e (by decide)).mpr ⟨1,?_⟩⟩
    rw [u]
    exact ⟨by decide,by decide,Or.inr (by decide)⟩
  · refine ⟨9, by decide, (fecha p e (by decide)).mpr ⟨2,?_⟩⟩
    rw [u]
    exact ⟨by decide,by decide,Or.inr (by decide)⟩
  · refine ⟨9, by decide, (fecha p e (by decide)).mpr ⟨1,?_⟩⟩
    rw [u]
    exact ⟨by decide,by decide,Or.inr (by decide)⟩
  · refine ⟨12, by decide, (fecha p e (by decide)).mpr ⟨2,?_⟩⟩
    rw [u]
    exact ⟨by decide,by decide,Or.inr (by decide)⟩

theorem no27 {d : Nat} (u : d<12) : ¬Posible 65535 16 d := by
  intro t
  obtain ⟨v,a,b,c⟩ := necesario (by omega : 2≤16+d) t
  rw [show peso 16 65535=16 by decide] at a b
  rw [show iterar 16 65535%3=2 by decide] at c
  have m := Nat.pow_le_pow_right (by decide : 0<2) (show 16+d≤27 by omega)
  have v1 : v≤1 := by
    by_cases l : 18≤16+v
    · have := Nat.pow_le_pow_right (by decide : 0<3) l
      omega
    omega
  rcases show v=0 ∨ v=1 by omega with rfl|rfl
  · have j : d=9 := by
      by_cases d1 : 16+d≤24
      · have := Nat.pow_le_pow_right (by decide : 0<2) d1
        omega
      by_cases d2 : 26≤16+d
      · have := Nat.pow_le_pow_right (by decide : 0<2) d2
        omega
      omega
    rw [j] at c
    revert c
    decide
  · by_cases d1 : 16+d≤26
    · have := Nat.pow_le_pow_right (by decide : 0<2) d1
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 27≤16+d by omega)
    omega

theorem conservaPeso (r t j : Nat) (l : j≤16) :
    peso j (r+589824*t)=peso j r := by
  have a : 2^j∣589824 := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (by decide)
  obtain ⟨u,g⟩ := a
  rw [g,Nat.mul_assoc]
  exact (alzar _ _ _).2

theorem padre {r : Nat} (p : r∈QuinceMenos.pendientes) : Firme r 16 := by
  rw [←EnlacePrevio.lista] at p
  obtain ⟨f,v,u⟩ := List.mem_map.mp p
  obtain ⟨r0,_,_,_,_,_,_,q⟩ := of_decide_eq_true (List.all_eq_true.mp prueba f v)
  obtain ⟨l,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp recuperan f v)
  have a : r+589824*(f.n/589824)=f.n := by rw [←u,←r0,Nat.mod_add_div]
  intro t j h
  by_cases z : j=0
  · rw [z]; simp [iterar]
  have s := (Vigentes.lee q j (by omega) (by omega)).1
  have b := conservaPeso r (f.n/589824) j h
  rw [a] at b
  rw [b,Nat.mul_one,Nat.mul_one] at s
  let n := r+589824*t
  have m : 2^j≤3^peso j n := by
    rw [show peso j n=peso j r from conservaPeso r t j h]
    omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ m)
    (Vigentes.pendiente j n)) (Nat.two_pow_pos j)

theorem todos28 {r : Nat} (p : r∈QuinceMenos.pendientes) :
    ∃ d, d≤12 ∧ Posible r 16 d := hasta28 (padre p)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 60000000 in
theorem testigo : 65535∈QuinceMenos.pendientes := by
  rw [←EnlacePrevio.lista]
  decide +kernel

#print axioms hasta28
#print axioms no27
#print axioms padre
#print axioms todos28
#print axioms testigo
end RamaImpar.VisitaUno
