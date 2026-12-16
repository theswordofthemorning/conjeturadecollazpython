/- Suficiencia para el coste mínimo de una entrada directa. La clase del
   auxiliar v módulo 27 coloca al visitante en el extremo derecho. -/
import EntradaDirecta
import PlazoOcho

namespace EntradaDirecta
open Salidas TresUnos

theorem elegir (i d b C : Nat) : ∃ v l t, C<v ∧ 27*l+7=2^i*v ∧
    3^(i+1)*v=b+1+2^d*t := by
  obtain ⟨u,pu,_,g⟩ := PlazoOcho.codigo (a:=i)
  let y := u+27*(C+b)
  have p : C<y ∧ b+1≤y := by unfold y; omega
  have m := Nat.le_mul_of_pos_left y (Nat.pow_pos (n:=i+1) (by decide : 0<3))
  have im : (3^(i+1)*27)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    simp
  obtain ⟨z,t,_,e⟩ := CosteAcceso.levantar d _ (3^(i+1)*y-(b+1)) im
  let v := y+27*z
  have j : 2^i*v%27=7 := by
    unfold v y
    rw [Nat.mul_add,Nat.mul_add (2^i) u, Nat.mul_left_comm (2^i) 27,
        Nat.mul_left_comm (2^i) 27 z, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 27 _),Nat.add_mod (2^i*u),
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 27 _),g]
  refine ⟨v,(2^i*v)/27,t,by unfold v; omega,by omega,?_⟩
  unfold v
  rw [Nat.mul_add,← Nat.mul_assoc (3^(i+1)) 27]
  omega

theorem balance {i d r b v l t : Nat}
    (p : 27*l+7=2^i*v) (q : 3^(i+1)*v=b+1+2^d*t) :
    27*(2^d*(3^r*t))+27*(3^r*(b+1))=3^(i+r+4)*v ∧
    27*(2^d*l)+7*2^d=2^(i+d)*v := by
  constructor
  · rw [show i+r+4=3+(r+(i+1)) by omega,Nat.pow_add 3 3,Nat.pow_add 3 r,
        Nat.mul_assoc (3^3),Nat.mul_assoc (3^r),q,Nat.mul_add (3^r) (b+1),
        Nat.mul_add (3^3),Nat.mul_left_comm (3^r) (2^d)]
    omega
  · rw [Nat.add_comm i,Nat.pow_add 2 d,Nat.mul_assoc (2^d),← p,Nat.mul_add (2^d),
        Nat.mul_left_comm (2^d) 27,Nat.mul_comm (2^d) 7]

theorem regreso {i d r b v l t : Nat} (a : iterar d b=2) (f : peso d b=r+2)
    (p : 27*l+7=2^i*v) (q : 3^(i+1)*v=b+1+2^d*t) :
    iterar (i+d) (81*l+20)=9*(3^r*t)+2 := by
  have e : 81*l+20+1=2^i*(3*v) := by rw [Nat.mul_left_comm]; omega
  have z := Triangulo.racha _ _ _ e
  rw [← Nat.mul_assoc,← Nat.pow_succ,q] at z
  rw [sumar,show iterar i (81*l+20)=b+2^d*t by omega, trasladar,a,f,
      Nat.add_comm r,Nat.pow_add 3 2,Nat.mul_assoc,Nat.add_comm 2]

theorem grande {i d r b v l t : Nat} (c : 2^(i+d)<3^(i+r+4))
    (p : 27*l+7=2^i*v) (q : 3^(i+1)*v=b+1+2^d*t)
    (h : 27*(3^r*(b+1))<v) : l<3^r*t := by
  obtain ⟨a,z⟩ := balance (r:=r) p q
  have g := Nat.mul_le_mul_right v (show 2^(i+d)+1≤3^(i+r+4) by omega)
  rw [Nat.add_mul,Nat.one_mul] at g
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  omega

theorem suficiente {r i d : Nat} (c : 2^(i+d)<3^(i+r+4)) (p : Regreso (r+2) d) :
    Entrada r (i+d) := by
  obtain ⟨b,_,a,w⟩ := p
  obtain ⟨v,l,t,g,u,z⟩ := elegir i d b (27*(3^r*(b+1)))
  exact ⟨t,81*l+20,⟨l,grande c u z g,Or.inr rfl⟩,regreso a w u z⟩

theorem exacto {r : Nat} (h : 8≤r) (j : Nat) :
    Entrada r j ↔ ∃ i d, j=i+d ∧ Regreso (r+2) d ∧ 2^j<3^(i+r+4) := by
  constructor
  · intro e
    rcases necesario e with l | g
    · omega
    · exact g
  · rintro ⟨i,d,rfl,b,c⟩
    exact suficiente c b

#print axioms elegir
#print axioms balance
#print axioms regreso
#print axioms grande
#print axioms suficiente
#print axioms exacto
end EntradaDirecta
