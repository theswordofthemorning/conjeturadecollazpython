/- Al retirar un impar en cada trayectoria se conserva la ecuación
   de alturas. El visitante puede tener cualquier número de pares finales. -/
import ZonaPar
namespace RamaImpar
set_option maxHeartbeats 2800000

theorem iniciaAltura {x y b a : Nat} (t : a=1 ∨ a=2)
    (u : 3*y+1=2^(b+1)*(3*x+a)) :
    ∃ D, Zona 2 (2^(b+1)) D ∧ y+(2*D+1)=2^(b+1)*(x+3) := by
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm (2^b) 3] at u
  let D := 2*2^b+(2^b*(3-a)-1)/3
  have p := Nat.two_pow_pos b
  have z : 3*D+1=3*(2*2^b)+2^b*(3-a) := by
    unfold D
    rcases t with rfl|rfl <;> omega
  rw [Nat.pow_succ']
  refine ⟨D,entraZona (d:=3-a) (by omega) z,?_⟩
  rw [Nat.mul_assoc 2 (2^b),Nat.mul_add (2^b) x 3]
  rcases t with rfl|rfl <;> omega

theorem balanceAltura {x y u v R D S b t : Nat}
    (f : y+(2*D+1)=R*(x+3)) (g : 3*v+1=2^(b+1)*y)
    (h : 3*u+1=2*(t+1)*x) (p : (t+1)*S=2^b*R) :
    3*(v+1)+2*(2^b*(2*D+1))+8*S=3*(S*(u+3))+6*((t+1)*S)+2 := by
  have a := congrArg (fun z => 2^b*z) f
  have c := congrArg (fun z => S*z) h
  rw [Nat.mul_add (2^b) y,←Nat.mul_assoc (2^b) R,←p,Nat.mul_add _ x] at a
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm S 3,
      show S*(2*(t+1)*x)=2*((t+1)*S*x) by ac_rfl] at c
  rw [Nat.pow_succ',Nat.mul_assoc] at g
  rw [Nat.mul_add S u]
  omega

theorem retiraAltura {x y u v r R D S b : Nat} (z : Zona r R D)
    (f : y+(2*D+1)=R*(x+3)) (g : 3*v+1=2^(b+1)*y)
    (h : 3*u+1=2*x) (p : S=2^b*R) :
    ∃ F, Zona (r+1) S F ∧ 4*F<5*S ∧ v+(2*F+1)=S*(u+3) := by
  have a := balanceAltura (t:=0) f g h (by simpa using p : (0+1)*S=2^b*R)
  let F := (S*(u+3)-(v+1))/2
  have b1 := Nat.mul_pos (Nat.two_pow_pos b) (show 0<2*D+1 by omega)
  have q : 3*F+1=2^b*(2*D+1+R) := by
    unfold F; rw [Nat.mul_add (2^b) _ R,←p]; omega
  have l := zonaImpar z p q
  exact ⟨F,l.1,l.2,by unfold F; omega⟩

theorem retiraParAltura {x y u v r R D S b k : Nat} (z : Zona r R D)
    (t : 2≤r) (c : R=2^k)
    (f : y+(2*D+1)=R*(x+3)) (g : 3*v+1=2^(b+1)*y)
    (h : 3*u+1=4*x) (p : 2*S=2^b*R) :
    ∃ F, Zona 0 S F ∧ 4*F<5*S ∧ v+(2*F+1)=S*(u+3) := by
  have a := balanceAltura (t:=1) f g h p
  let F := (S*(u+3)-(v+1))/2
  have l := z.bajo
  rw [show suelo r=7 by unfold suelo; split <;> (try split) <;> omega] at l
  have g1 := Nat.mul_le_mul_left (2^b) (show R+1≤2*D+1 by omega)
  rw [Nat.mul_add (2^b) R,Nat.mul_one,←p] at g1
  have b1 := Nat.two_pow_pos b
  have q : 3*F+1+2*S=2^b*(2*D+1) := by unfold F; omega
  have l1 := zonaPar z t c p q
  exact ⟨F,l1.1,l1.2,by unfold F; omega⟩

#print axioms iniciaAltura
#print axioms retiraAltura
#print axioms retiraParAltura
end RamaImpar
