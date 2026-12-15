/- Tritonas. En un corte con peso efectivo a lo sumo 38,
   los dos lados tienen que ser proporcionales. -/
import MargenTreintaOcho
import ColaPotencias
namespace Tritonas.Margen
open Reinicios Salidas TresMarcas.Ultimo.Potencias

theorem aditivo (t x : Nat) :
    3^(peso t x) ≤ 3^t ∧ 2^t*iterar t x ≤ 3^(peso t x)*x+3^t := by
  induction t generalizing x with
  | zero => simp [peso, iterar]
  | succ t ih =>
    obtain ⟨p,u⟩ := ih (T x)
    have e : 2*T x≤3^(x%2)*x+1 := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with v|v <;> simp [v] <;> omega
    have m := Nat.mul_le_mul_left (3^(peso t (T x))) e
    rw [peso,iterar,Nat.pow_add,Nat.pow_succ,Nat.pow_succ]
    constructor
    · rcases Nat.mod_two_eq_zero_or_one x with v|v <;> rw [v] <;> omega
    grind

theorem escala {k t : Nat} (hk : 22≤k) (ht : t+6≤k) :
    67108864*3^t ≤ 2^t*3^(k+1) := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le ht
  have a : 67108864 ≤ 2^(t+s)*3^7 := by
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 16≤t+s by omega)
    omega
  have b := Nat.mul_le_mul_right (3^t) a
  have c := Nat.mul_le_mul_left (2^t*3^7*3^t)
    (Nat.pow_le_pow_left (by decide : 2≤3) s)
  rw [Nat.pow_add] at b
  rw [show k+1=7+t+s by omega,Nat.pow_add,Nat.pow_add]
  grind

theorem plazo {k t l : Nat} (hk : 22≤k) (h : t+l≤2*k+1) (a : 3^(k+1)≤2^l) :
    t+6≤k := by
  have d : 2^(k+6)<3^(k+1) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    have p := Nat.pow_le_pow_left (by decide : 2≤3) n
    have u := Nat.pow_pos (by decide : 0<2) (n:=n)
    rw [show 22+n+6=28+n by omega,show 22+n+1=23+n by omega,Nat.pow_add,Nat.pow_add]
    omega
  apply Nat.le_of_not_gt
  intro n
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show l≤k+6 by omega)
  omega

theorem tamanos {k t l w : Nat} (hk : 22≤k) (h : t+l≤2*k+1) (u : 0<w)
    (v : iterar l w=1) (p : peso l w=k+1) :
    67108864*3^t ≤ 2^(t+l) ∧ 67108864*(2^t*w) ≤ 2^(t+l) := by
  have g := Vigentes.pendiente l w
  rw [p,v,Nat.mul_one] at g
  have a := Nat.le_trans (Nat.le_mul_of_pos_right _ u) g
  have b := escala hk (plazo hk h a)
  have z := Nat.pow_le_pow_right (by decide : 0<3) (show 23≤k+1 by omega)
  have y := Nat.mul_le_mul_right w (show 67108864≤3^(k+1) by omega)
  rw [Nat.pow_add]
  refine ⟨Nat.le_trans b (Nat.mul_le_mul_left _ a),?_⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans y g)

theorem ajuste {u v t D : Nat}
    (o : (v=3*u+2 ∧ D=peso t v+1) ∨ (u=3*v+2 ∧ peso t v=D+1)) :
    3^(peso t v)*v ≤ 3^D*u+2*3^t ∧ 3^D*u ≤ 3^(peso t v)*v+2*3^t := by
  have p := (aditivo t v).1
  rcases o with ⟨a,b⟩|⟨a,b⟩
  · rw [b,Nat.pow_succ]
    have := congrArg (fun z => 3^(peso t v)*z) a
    grind
  rw [b,Nat.pow_succ] at p ⊢
  rw [a]
  grind

theorem proporcional {k t l w u v D : Nat} (hk : 22≤k) (h : t+l≤2*k+1)
    (c : 0<w) (a : iterar l w=1) (b : peso l w=k+1)
    (z : iterar t v=2^l+w) (y : iterar (t+l) u=1)
    (o : (v=3*u+2 ∧ D=peso t v+1) ∨ (u=3*v+2 ∧ peso t v=D+1))
    (d : D≤38) : peso (t+l) u=D := by
  obtain ⟨m,n⟩ := tamanos hk h c a b
  obtain ⟨e,f⟩ := ajuste o
  have s := Vigentes.pendiente t v
  have r := (aditivo t v).2
  rw [z,Nat.mul_add,←Nat.pow_add] at s r
  have pos := Nat.pow_pos (by decide : 0<2) (n:=t+l)
  have u1 : 16777216*(3^D*u)+2^(t+l)>16777216*2^(t+l) := by omega
  have u2 : 16777217*2^(t+l)>16777216*(3^D*u) := by omega
  rcases Nat.lt_trichotomy (peso (t+l) u) D with lt|eq|gt
  · have w := margen treintaOcho y lt d
    unfold Lejos at w
    rw [Nat.mul_assoc (2^24)] at w
    omega
  · exact eq
  have q := Nat.mul_le_mul_right u
    (Nat.pow_le_pow_right (by decide : 0<3) (show D+1≤peso (t+l) u by omega))
  rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc] at q
  have g := Vigentes.pendiente (t+l) u
  rw [y,Nat.mul_one] at g
  omega

#print axioms aditivo
#print axioms tamanos
#print axioms proporcional
end Tritonas.Margen
