import PrimerCorte

/- Mover el parámetro por el período del corte recorre exactamente
   una vez los tritos adicionales en cada una de las dos posiciones. -/
namespace TritosCorte
open PrimerCorte

theorem impar (v : Nat) : 3^v%2=1 := by
  induction v with
  | zero => rfl
  | succ v ih => rw [Nat.pow_succ]; omega

theorem cancela {m : Nat} (h : 0<m) (a : Nat) :
    ∃ u,∀ x,(u+((a+x)%m))%m=x%m := by
  have q : a%m<m := Nat.mod_lt _ h
  refine ⟨m-a%m,fun x=>?_⟩
  rw [Nat.add_mod_mod,←Nat.add_assoc,←Nat.mod_add_mod (m-a%m+a) m x,
      ←Nat.add_mod_mod (m-a%m) a m,show m-a%m+a%m=m by omega,Nat.mod_add_mod,Nat.add_mod_left]

theorem quita {m x y : Nat} (h : m%2=1) (p : (2*x)%m=(2*y)%m) :
    x%m=y%m := by
  let u:=(m+1)/2
  have e : u*2=m+1 := by unfold u; omega
  have k:=congrArg (fun r=>u*r%m) p
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod,←Nat.mul_assoc,←Nat.mul_assoc u 2 y,e,
      Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_add_mod,Nat.mul_add_mod] at k
  exact k

theorem doble {m x y : Nat} (h : m%2=1) (k : Nat) (a : Nat)
    (p : (a+2^k*x)%m=(a+2^k*y)%m) : x%m=y%m := by
  obtain ⟨u,r⟩:=cancela (m:=m) (by omega) a
  have q : (2^k*x)%m=(2^k*y)%m:=by rw [←r,←r (2^k*y),p]
  clear p
  induction k with
  | zero => simpa using q
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at q
    exact ih (quita h q)

theorem consigue {m : Nat} (h : m%2=1) (k a z : Nat) :
    ∃ q<m,(a+2^k*q)%m=z%m := by
  induction k generalizing a z with
  | zero =>
    have b : 0<m:=by omega
    let u:=z+(m-a%m)
    refine ⟨u%m,Nat.mod_lt _ b,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,Nat.add_mod_mod]
    unfold u
    have := Nat.mod_lt a b
    rw [Nat.add_comm z,←Nat.add_assoc,←Nat.mod_add_mod (a+(m-a%m)) m z,
        ←Nat.mod_add_mod a m (m-a%m),
      show a%m+(m-a%m)=m by omega,Nat.mod_add_mod,Nat.add_mod_left]
  | succ k ih =>
    obtain ⟨u,p⟩:=ih a z
    let r:=((m+1)/2*u)%m
    refine ⟨r,Nat.mod_lt _ (by omega),?_⟩
    have f : 2*r%m=u%m:=by
      unfold r
      rw [Nat.mul_mod_mod,←Nat.mul_assoc,show 2*((m+1)/2)=m+1 by omega,
        Nat.add_mul,Nat.one_mul,Nat.mul_add_mod]
    have d : 2^k*(2*r)%m=2^k*u%m:= by rw [←Nat.mul_mod_mod _ (2*r) m,f,Nat.mul_mod_mod]
    rw [Nat.pow_succ,Nat.mul_assoc,←Nat.add_mod_mod a _ m,d,Nat.add_mod_mod]
    exact p.2

def puesto (k a d t n b q : Nat) :=
  let u:=t+2^k*q
  u+(corte (tabla k a d u) n+b)

theorem una_vez (k a d t n b v z : Nat) :
    ∃ q<3^v, puesto k a d t n b q%3^v=z%3^v ∧
      ∀ i<3^v,puesto k a d t n b i%3^v=z%3^v → i=q := by
  unfold puesto
  simp only [indice]
  obtain ⟨q,p,r⟩:=consigue (impar v) k (t+(corte (tabla k a d t) n+b)) z
  refine ⟨q,p,r,fun i l e=>?_⟩
  have c:=doble (impar v) k _ (e.trans r.symm)
  rw [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt p] at c
  exact c

#print axioms consigue
#print axioms una_vez
end TritosCorte
