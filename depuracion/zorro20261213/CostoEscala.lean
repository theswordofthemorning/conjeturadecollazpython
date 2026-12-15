/- Separación para las dos desigualdades del certificado de prefijo. -/
import RestoEscala
import SepararEscala
namespace Franjas.Escala
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 4500000

theorem pesoMax (j u : Nat) : peso j u≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [(ultimo j u).2]; omega

theorem visitante (j u : Nat) : 2^j*iterar j u≤3^peso j u*(u+2^j) := by
  induction j generalizing u with
  | zero => simp [peso,iterar]
  | succ j ih =>
    rw [iterar,peso,Nat.pow_succ',Nat.pow_add,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (ih (T u)))
    rw [Nat.mul_left_comm, Nat.mul_comm (3^(u%2)), Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h := Nat.two_pow_pos j
    rcases marcha u with ⟨e,v⟩|⟨e,v⟩ <;> rw [e] <;> omega

theorem costo {r i : Nat} (p : ∀ k≤i, r≤iterar k r) :
    (3*r-i)*(2^i*iterar i r) ≤ 3*r*(3^peso i r*r) := by
  induction i with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have g := ih fun k hk => p k (by omega)
    have s := p i (by omega)
    rw [(ultimo i r).1,(ultimo i r).2,Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
    rcases marcha (iterar i r) with ⟨a,e⟩|⟨a,e⟩
    · rw [a,Nat.pow_zero,Nat.mul_one,←e]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) g
    rw [a,Nat.pow_one,←e,Nat.mul_left_comm _ (2^i)]
    have m : (3*r-(i+1))*(3*iterar i r+1)≤3*((3*r-i)*iterar i r) := by
      by_cases d : 3*r≤i
      · rw [Nat.sub_eq_zero_of_le (by omega : 3*r≤i+1),Nat.zero_mul]; omega
      have f : 3*r-i=(3*r-(i+1))+1 := by omega
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3,f,Nat.add_mul,Nat.one_mul]
      omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ m)
    rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm (2^i)]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 g) (Nat.le_of_eq (by ac_rfl))

theorem costoso {A B D b W n x u : Nat} (d : D*b=W*A) (hd : 0<D)
    (f : A*n≤B*x) (s : W*x≤D*(u+W)) : b*n≤B*(u+W) := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [←Nat.mul_assoc,d,Nat.mul_assoc,Nat.mul_left_comm D]
  exact Nat.le_trans (Nat.mul_le_mul_left W f)
    (by rw [Nat.mul_left_comm W]; exact Nat.mul_le_mul_left B s)

theorem barato {A B D b W r X m i : Nat} (d : D*b=W*A) (hd : 0<D)
    (f : (3*r-i)*(B*X)≤3*r*(A*r)) (s : D*m≤W*X) :
    (3*r-i)*(B*m)≤3*r*(b*r) := by
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = (3*r-i)*(B*(D*m)) := by ac_rfl
    _ ≤ (3*r-i)*(B*(W*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s)
    _ = W*((3*r-i)*(B*X)) := by ac_rfl
    _ ≤ W*(3*r*(A*r)) := Nat.mul_le_mul_left _ f
    _ = 3*r*((W*A)*r) := by ac_rfl
    _ = _ := by rw [←d]; ac_rfl

theorem grandeImposible {B b G W n u : Nat} (e : (G+1)*B≤G*b)
    (a : b*n≤B*(u+W)) (hb : 0<B) (v : u<n) (z : G*W<n) : False := by
  have t := Nat.le_trans (Nat.mul_le_mul_right n e)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left G a)
  rw [Nat.mul_right_comm (G+1),Nat.mul_comm _ B,Nat.mul_left_comm G B] at t
  have y := Nat.le_of_mul_le_mul_left t hb
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] at y
  have := Nat.mul_le_mul_left G (Nat.le_of_lt v)
  omega

theorem margen {B b G r i m : Nat} (e : (G+1)*b≤G*B)
    (a : (3*r-i)*(B*m)≤3*r*(b*r)) (hb : 0<B) (z : (G+1)*i<3*r) :
    m<r ∧ b<B := by
  have bB : b<B := by
    rw [Nat.add_mul,Nat.one_mul] at e
    apply Nat.lt_of_not_ge
    intro v
    have := Nat.mul_le_mul_left G v
    omega
  refine ⟨?_,bB⟩
  apply Nat.lt_of_not_ge
  intro y
  have t := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ y)) a
  rw [←Nat.mul_assoc,←Nat.mul_assoc (3*r)] at t
  have u := Nat.le_of_mul_le_mul_right t (by omega : 0<r)
  have g := Nat.mul_le_mul_left (G+1) u
  rw [Nat.mul_left_comm (G+1) (3*r)] at g
  have f := Nat.le_trans g (Nat.mul_le_mul_left (3*r) e)
  rw [←Nat.mul_assoc,←Nat.mul_assoc (3*r)] at f
  have w := Nat.le_of_mul_le_mul_right f hb
  rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul,Nat.mul_comm G] at w
  omega

#print axioms margen
end Franjas.Escala
