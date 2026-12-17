/- Una clase más gruesa, más corta y con al menos la misma
   ganancia domina también después del mismo paso directo. -/
import ContinuacionTernaria
namespace DominioTernario
variable {s r i j u v x y e : Nat}

def Domina (s i x r j y : Nat) :=
  s≤r ∧ i≤j ∧ x%3^s=y%3^s ∧ 3^r*2^i≤3^s*2^j

def Paso (s x e u : Nat) :=
  (2*u)%3^(s+e)=(3^e*x+e)%3^(s+e)

theorem cancelar (a : (2*x)%3^r=(2*y)%3^r) : x%3^r=y%3^r := by
  have c : Nat.Coprime (3^r) 2 := Nat.Coprime.pow_left r (by decide)
  have d {x y : Nat} (q : (2*x)%3^r=(2*y)%3^r) : 3^r ∣ x-y := by
    obtain ⟨k,l,t⟩ := Nat.mod_eq_mod_iff.mp q
    have w : 3^r ∣ l*3^r-k*3^r :=
      Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    rw [show l*3^r-k*3^r=2*x-2*y by omega,← Nat.mul_sub] at w
    exact c.dvd_of_dvd_mul_left w
  obtain ⟨k,t⟩ := d a
  obtain ⟨l,z⟩ := d a.symm
  exact Nat.mod_eq_mod_iff.mpr ⟨l,k,by rw [Nat.mul_comm l,Nat.mul_comm k]; omega⟩

theorem extender (q : (x%3^s)=(y%3^s)) (e : Nat) :
    (3^e*x+e)%3^(s+e)=(3^e*y+e)%3^(s+e) := by
  obtain ⟨k,l,b⟩ := Nat.mod_eq_mod_iff.mp q
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨k,l,?_⟩
  rw [Nat.pow_add]
  have g := Nat.mul_left_comm (3^e) k (3^s)
  have h := Nat.mul_left_comm (3^e) l (3^s)
  have t := congrArg (fun a => 3^e*a) b
  simp only [Nat.mul_add,g,h,Nat.mul_comm (3^e) (3^s)] at t
  omega

theorem conservar (b : Domina s i x r j y) (p : Paso s x e u) (q : Paso r y e v) :
    Domina (s+e) (i+1) u (r+e) (j+1) v := by
  obtain ⟨a,h,c,z⟩ := b
  refine ⟨by omega,by omega,?_,?_⟩
  · have w := Nat.pow_dvd_pow 3 (show s+e≤r+e by omega)
    have t := congrArg (fun v => v%3^(s+e)) q
    simp only [Nat.mod_mod_of_dvd _ w] at t
    exact cancelar (p.trans ((extender c e).trans t.symm))
  have t := Nat.mul_le_mul_right (3^e*2) z
  rw [Nat.pow_add 3 r e,Nat.pow_add 3 s e,Nat.pow_succ 2 i,Nat.pow_succ 2 j]
  rw [Nat.mul_mul_mul_comm (3^r) (3^e) (2^i) 2,
      Nat.mul_mul_mul_comm (3^s) (3^e) (2^j) 2]
  exact t

theorem margen : 10^10 * 189431015052504933763382443 * 1129688591113501604562859103619834742021264785 <
    5403433441 * 1339996239280201224570273792 * 295553729166063416637485529085999605686971696 := by decide

end DominioTernario
#print axioms DominioTernario.cancelar
#print axioms DominioTernario.extender
#print axioms DominioTernario.conservar
#print axioms DominioTernario.margen
