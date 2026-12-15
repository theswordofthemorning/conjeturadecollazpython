/- La traslación X+7 conserva desplazamientos positivos con sólo
   dos impares de separación. Los relojes siguen siendo independientes. -/
import UsaTablaDos
namespace RamaImpar
set_option maxHeartbeats 3000000

theorem arranqueDos {x y b a : Nat} (t : a=1 ∨ a=2)
    (u : 3*y+1=2^(b+1)*(3*x+a)) :
    ∃ C, ZonaDos 1 (b+1) C ∧ y+(2*C+1)=2^(b+1)*(x+7) := by
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm (2^b) 3] at u
  let C := 3*(2*2^b)+(2^b*(3-a)-1)/3
  have p := Nat.two_pow_pos b
  have z : 3*C+1=9*2^(b+1)+2^b*(3-a) := by
    unfold C; rw [Nat.pow_succ']
    rcases t with rfl|rfl <;> omega
  refine ⟨C,⟨by omega,?_,?_,?_,origenCorrecto (d:=3-a) (by omega) z⟩,?_⟩
  all_goals rw [Nat.pow_succ' (m:=2)] at z
  all_goals try rw [Nat.pow_succ' (m:=2)]
  all_goals try rw [Nat.mul_assoc 2 (2^b),Nat.mul_add (2^b) x 7]
  all_goals rcases t with rfl|rfl <;> omega

theorem balanceDos {x y u v R C S b t : Nat}
    (f : y+(2*C+1)=R*(x+7)) (g : 3*v+1=2^(b+1)*y)
    (h : 3*u+1=2*(t+1)*x) (p : (t+1)*S=2^b*R) :
    3*(v+1)+2*(2^b*(2*C+1))+20*S=3*(S*(u+7))+14*((t+1)*S)+2 := by
  have a := congrArg (fun z => 2^b*z) f
  have c := congrArg (fun z => S*z) h
  rw [Nat.mul_add (2^b) y,←Nat.mul_assoc (2^b) R,←p,Nat.mul_add _ x] at a
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm S 3,
      show S*(2*(t+1)*x)=2*((t+1)*S*x) by ac_rfl] at c
  rw [Nat.pow_succ',Nat.mul_assoc] at g
  rw [Nat.mul_add S u]
  omega

theorem avanzaDos {x y u v r k C b t : Nat} (z : ZonaDos r k C) (a : t≤1) (l : t≤r)
    (f : y+(2*C+1)=2^k*(x+7)) (g : 3*v+1=2^(b+1)*y)
    (h : 3*u+1=2*(t+1)*x) :
    ∃ F, ZonaDos (1-t) (k+b-t) F ∧ 4*F<13*2^(k+b-t) ∧ v+(2*F+1)=2^(k+b-t)*(u+7) := by
  let S := 2^(k+b-t)
  have p : (t+1)*S=2^b*2^k := by
    unfold S
    have := z.minK
    rw [show t+1=2^t by rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> decide,
        ←Nat.pow_add,Nat.add_sub_of_le (by omega : t≤k+b),Nat.add_comm k b,Nat.pow_add]
  have y1 := balanceDos f g h p
  have R : 2≤2^k := Nat.pow_le_pow_right (n:=2) (by decide) z.minK
  have b1 := Nat.two_pow_pos b
  have s1 : 0<S := Nat.two_pow_pos _
  let F := (S*(u+7)-(v+1))/2
  have su : 8*C+4≤27*2^k := by have := z.alto; omega
  have d := Nat.mul_le_mul_left (2^b) su
  rw [Nat.mul_add,Nat.mul_left_comm (2^b) 8,Nat.mul_comm (2^b) 4,
      Nat.mul_left_comm (2^b) 27,←p] at d
  have u1 : 2^b*(2*C+1)=2*(2^b*C)+2^b := by rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_one]
  have c1 : 2≤2^b*C+1 := by have := Nat.mul_pos b1 z.pos; omega
  have e : 2^b*(2*C+1)+3*(1-t)*S=3*F+(1+4*t*S) ∧
      1≤F ∧ (1≤1-t → S<F) ∧ 4*F<13*S ∧ v+(2*F+1)=S*(u+7) := by
    unfold F
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · simp only [Nat.zero_add,Nat.one_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul] at p y1 d ⊢
      omega
    · have y3 := Nat.mul_le_mul_left (2^b) (show 2^k+1≤C by have := z.bajo l; omega)
      rw [Nat.mul_add,Nat.mul_one,←p] at y3
      simp only [Nat.reduceAdd,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at p y1 y3 d ⊢
      omega
  obtain ⟨eq,v1,v2,v3,v4⟩ := e
  have w := mueveCorrecto z a l eq
  refine ⟨F,⟨w.1,v1,v2,?_,w.2⟩,v3,v4⟩
  change 3*F<10*S
  omega

#print axioms arranqueDos
#print axioms avanzaDos
end RamaImpar
