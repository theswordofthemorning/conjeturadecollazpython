/- En cualquier intervalo de longitud 3^k, 4^j recorre todas las
   unidades de resto uno módulo tres en el módulo 3^(k+1). -/
namespace GiroCuatro
set_option maxHeartbeats 1800000

theorem giro (k : Nat) : ∃ z, 4^(3^k)=1+3^(k+1)*(3*z+1) := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+3^k*(3*z+1)^2+(3^k)^2*(3*z+1)^3,?_⟩
    rw [Nat.pow_succ 3 k,Nat.pow_mul,h,Nat.pow_succ 3 (k+1),Nat.pow_succ 3 k]
    grind

theorem conserva (j q : Nat) : 4^j*q%3=q%3 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  simp

theorem sube {d a b t u : Nat} (e : a=b+d*t) (p : t%3=u%3) :
    a%(d*3)=(b+d*u)%(d*3) := by
  rw [e,Nat.add_mod,Nat.mul_mod_mul_left,Nat.add_mod b (d*u),
      Nat.mul_mod_mul_left,p]

theorem tres {a b d t u l z : Nat} (e : a=b+d*t) (h : a%3≠0)
    (g : 4^l=1+d*(3*z+1)) :
    a%(d*3)=(b+d*u)%(d*3) ∨
    (4^l*a)%(d*3)=(b+d*u)%(d*3) ∨
    (4^l*(4^l*a))%(d*3)=(b+d*u)%(d*3) := by
  let t1 := t+(3*z+1)*a
  let t2 := t1+(3*z+1)*(4^l*a)
  have e1 : 4^l*a=b+d*t1 := by
    unfold t1
    rw [g,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add d,← Nat.add_assoc,e]
  have e2 : 4^l*(4^l*a)=b+d*t2 := by
    unfold t2
    rw [Nat.mul_add d,← Nat.add_assoc,← e1]
    conv => lhs; arg 1; rw [g]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have h1 : (3*z+1)*a%3=a%3 := by
    rw [Nat.mul_mod,show (3*z+1)%3=1 by omega]
    simp
  have h2 : (3*z+1)*(4^l*a)%3=a%3 := by
    rw [Nat.mul_mod,show (3*z+1)%3=1 by omega,conserva]
    simp
  by_cases p : t%3=u%3
  · exact Or.inl (sube e p)
  by_cases p1 : t1%3=u%3
  · exact Or.inr (Or.inl (sube e1 p1))
  have k : t2%3=u%3 := by
    unfold t2 t1 at *
    rw [Nat.add_mod t,h1] at p1
    rw [Nat.add_mod,h2,Nat.add_mod t,h1]
    rcases (show a%3=1 ∨ a%3=2 by omega) with q|q <;>
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with w|w|w <;>
      rw [q,w] at p1 ⊢ <;> omega
  exact Or.inr (Or.inr (sube e2 k))

theorem recorre (k i q c : Nat) (p : q%3≠0) (h : q%3=c%3) :
    ∃ j, i≤j ∧ j<i+3^k ∧ (4^j*q)%3^(k+1)=c%3^(k+1) := by
  induction k with
  | zero => exact ⟨i,by omega,by simp,(conserva i q).trans h⟩
  | succ k ih =>
    obtain ⟨j,lo,hi,e⟩ := ih
    obtain ⟨z,g⟩ := giro k
    let d := 3^(k+1)
    have v := Nat.mod_add_div (4^j*q) d
    rw [show (4^j*q)%d=c%d from e] at v
    have s := tres (u:=c/d) v.symm (by rw [conserva]; exact p) g
    rw [Nat.mod_add_div] at s
    rw [Nat.pow_succ 3 (k+1),Nat.pow_succ 3 k]
    rcases s with a|a|a
    · exact ⟨j,lo,by omega,a⟩
    · exact ⟨3^k+j,by omega,by omega,by rw [Nat.pow_add,Nat.mul_assoc]; exact a⟩
    · exact ⟨3^k+(3^k+j),by omega,by omega,by
        rw [Nat.pow_add,Nat.mul_assoc,Nat.pow_add,Nat.mul_assoc]; exact a⟩

theorem alcanza (k i q c : Nat) (p : q%3≠0) (h : q%3=c%3) (l : c<3^(k+1)) :
    ∃ j t, i≤j ∧ j<i+3^k ∧ 4^j*q=c+3^(k+1)*t := by
  obtain ⟨j,u,v,e⟩ := recorre k i q c p h
  rw [Nat.mod_eq_of_lt l] at e
  exact ⟨j,4^j*q/3^(k+1),u,v,by rw [← e,Nat.mod_add_div]⟩

#print axioms recorre
#print axioms alcanza
end GiroCuatro
