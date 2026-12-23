import CodexBMarcasAltura

/- Codex B · Se pueden prolongar unas divisiones por dos hasta
   cualquier unidad prescrita, sin cambiar una lista finita de tritos. -/
namespace CodexBPasoTernario
open Salidas
variable {a u t d v w n r k i : ℕ}

theorem salto (k : ℕ) : ∃ r w, 2^r=1+3^(k+1)*w ∧ w%3=1 := by
  induction k with
  | zero => exact ⟨2,1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨r,w,f,t⟩ := ih
    let d := 3^k*w
    refine ⟨r*3,w*(1+3*d+3*d^2),?_,?_⟩
    · rw [pow_mul,f,pow_succ,pow_succ,pow_succ]
      unfold d
      ring
    rw [show w*(1+3*d+3*d^2)=w+3*(w*d+w*d^2) by ring]
    omega

theorem unidad (u : ℕ) (p : u%3≠0) (i : ℕ) : (2^i*u)%3≠0 := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    omega

theorem uno (p : a%3≠0) (q : u%3≠0) (n : ℕ) :
    ∃ i v, n≤i ∧ 2^i*u=a+3*v := by
  let i := n+a
  have h := unidad _ q i
  have l : a≤2^i*u := by
    have t : i<2^i := Nat.lt_pow_self (by decide)
    have m := Nat.le_mul_of_pos_right (2^i) (show 0<u by omega)
    unfold i at *
    omega
  by_cases e : (2^i*u)%3=a%3
  · exact ⟨i,(2^i*u-a)/3,by unfold i;omega,by omega⟩
  exact ⟨i+1,(2*(2^i*u)-a)/3,by unfold i;omega,by rw [pow_succ',mul_assoc];rcases (show a%3=1 ∨ a%3=2 by omega) with z|z <;> omega⟩

theorem corrige (f : 2^i*u=a+3^(k+1)*v) (p : a%3≠0)
    (g : 2^r=1+3^(k+1)*w) (h : w%3=1) :
    2^(r+i)*u=a+3^(k+1)*(v+w*(2^i*u)) ∧
    (w*(2^i*u))%3=a%3 ∧ a%3≠0 := by
  constructor
  · rw [pow_add,g,mul_assoc,add_mul,one_mul]
    conv => lhs;lhs;rw [f]
    ring
  have b : (2^i*u)%3=a%3 := by rw [f,pow_succ, mul_comm _ 3,mul_assoc];omega
  exact ⟨by rw [Nat.mul_mod,h,b,one_mul,Nat.mod_mod],p⟩

theorem ajusta (p : a%3≠0) (q : u%3≠0) (n k : ℕ) :
    ∃ i v, n≤i ∧ 2^i*u=a+3^k*v := by
  induction k with
  | zero =>
    obtain ⟨i,v,t,f⟩ := uno p q n
    exact ⟨i,3*v,t,by simpa⟩
  | succ k ih =>
    cases k with
    | zero => simpa using uno p q n
    | succ k =>
      obtain ⟨i,v,t,f⟩ := ih
      obtain ⟨r,w,g,h⟩ := salto k
      obtain ⟨f',l,_⟩ := corrige f p g h
      obtain ⟨f'',l',_⟩ := corrige f' p g h
      have paso (j s : ℕ) (b : n≤j) (u' : 2^j*u=a+3^(k+1)*s) (c : s%3=0) :
          ∃ i v, n≤i ∧ 2^i*u=a+3^(k+2)*v := by
        refine ⟨j,s/3,b,?_⟩
        rw [u',show k+2=(k+1)+1 by omega,pow_succ _ (k+1),mul_assoc,show 3*(s/3)=s by omega]
      by_cases d : v%3=0
      · exact paso _ _ t f d
      by_cases e : (v+w*(2^i*u))%3=0
      · exact paso _ _ (by omega : n≤r+i) f' e
      exact paso _ _ (by omega : n≤r+(r+i)) f'' (by rcases (show a%3=1 ∨ a%3=2 by omega) with z|z <;> omega)

theorem negativas (p : u%3≠0) (n k : ℕ) :
    ∃ i, n≤i ∧ 3^k∣2^i*u+5 := by
  have a : 5<3^(k+2) := by
    have h := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤k+2)
    omega
  have b : (3^(k+2)-5)%3≠0 := by rw [pow_succ] at *;omega
  obtain ⟨i,v,t,f⟩ := ajusta b p n k
  refine ⟨i,t,9+v,?_⟩
  rw [f,add_right_comm,Nat.sub_add_cancel a.le,pow_add]
  ring

theorem baja (i u : ℕ) : iterar i (2^i*u)=u := by
  induction i with
  | zero => simp [iterar]
  | succ i ih =>
    rw [pow_succ',mul_assoc,iterar]
    simpa [T] using ih

theorem acotada (j : ℕ) (t : j≤i) : iterar j (2^i*u)≤2^i*u := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    rw [pow_succ',mul_assoc,iterar,show T (2*(2^d*u))=2^d*u by simp [T]]
    have := ih (i:=d) (by omega)
    omega

end CodexBPasoTernario

#print axioms CodexBPasoTernario.salto
#print axioms CodexBPasoTernario.ajusta
#print axioms CodexBPasoTernario.negativas
#print axioms CodexBPasoTernario.baja
#print axioms CodexBPasoTernario.acotada
