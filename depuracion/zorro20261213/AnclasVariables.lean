/- Tras alinear los impares, las visitas se comparan con el centro
   en el corte 16 usando un factor R=2^k y un desplazamiento D. -/
import CruceCorto
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

def cortaAncla (A k D g x : Nat) : Bool :=
  let M := 3^g
  let y := (2^k*(x+A)+M*(2*D+1)-(2*D+1))%M
  (y+(2*D+1))%M==(2^k*(x+A))%M &&
  seco (g+(6-k)+1) y g (6-k) (2^k*3^11) (2^16)

def ramasAncla (A k D : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | b+1,g,x =>
    cortaAncla A k D g x || imposible (g+6) g 5 x ||
      (ramasAncla A k D b (g+1) x &&
       ramasAncla A k D b (g+1) (x+3^g) &&
       ramasAncla A k D b (g+1) (x+2*3^g))

def listaAncla (k : Nat) : Bool :=
  let R := 2^k
  (List.range (2*R)).all fun D =>
    if 2≤D ∧ 2*R≤11*D ∧ 4*D<5*R ∧ D≠R ∧ (R=8 → D≠2) then
      ramasAncla 3 k D 12 0 0
    else true

theorem anclaCorrecta {A k D g x n t j m : Nat} (p : iterar 16 n=x+3^g*t)
    (a : iterar j m+(2*D+1)=2^k*(iterar 16 n+A))
    (u : j≤peso j m+(6-k)) (v : 2^j*(2^k*3^11)≤3^(peso j m)*2^16)
    (c : cortaAncla A k D g x=true) : False := by
  unfold cortaAncla at c
  dsimp only at c
  rw [Bool.and_eq_true,beq_iff_eq] at c
  have f : (iterar j m+(2*D+1))%3^g=(2^k*(x+A))%3^g := by
    rw [a,p,Nat.add_right_comm x _ A,Nat.mul_add (2^k),
        Nat.mul_left_comm (2^k) (3^g),Nat.add_mul_mod_self_left]
  have z := cancelaModulo (A:=1) (D:=2*D+1) (by simp)
    (by simpa using f.trans c.1.symm : (1*iterar j m+(2*D+1))%3^g=
      (1*((2^k*(x+A)+3^g*(2*D+1)-(2*D+1))%3^g)+(2*D+1))%3^g)
  have q := Nat.mod_add_div (iterar j m) (3^g)
  rw [z,Nat.mod_mod] at q
  exact secoCorrecto c.2 q.symm u v

theorem leeRamas {A k D g x n t j m b : Nat} (p : iterar 16 n=x+3^g*t)
    (a : iterar j m+(2*D+1)=2^k*(iterar 16 n+A))
    (u : j≤peso j m+(6-k)) (v : 2^j*(2^k*3^11)≤3^(peso j m)*2^16)
    (h : 11≤peso 16 n) (l : b+g≤12) (c : ramasAncla A k D b g x=true) : False := by
  induction b generalizing g x t with
  | zero => simp [ramasAncla] at c
  | succ b ih =>
    rw [ramasAncla] at c
    simp only [Bool.or_eq_true,Bool.and_eq_true] at c
    rcases c with (c|c)|⟨⟨c0,c1⟩,c2⟩
    · exact anclaCorrecta p a u v c
    · exact leeImposible c p (by omega) (by omega)
    have eq : x+3^g*t=x+t%3*3^g+3^(g+1)*(t/3) := by
      conv => lhs; rhs; rhs; rw [←Nat.mod_add_div t 3]
      rw [Nat.mul_add (3^g),←Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc (3^g) 3,Nat.mul_comm _ (t%3)]
    rw [eq] at p
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with r|r|r
    · rw [r,Nat.zero_mul,Nat.add_zero] at p
      exact ih p (by omega) c0
    · rw [r,Nat.one_mul] at p
      exact ih p (by omega) c1
    · rw [r] at p
      exact ih p (by omega) c2

#print axioms leeRamas
end RamaImpar
