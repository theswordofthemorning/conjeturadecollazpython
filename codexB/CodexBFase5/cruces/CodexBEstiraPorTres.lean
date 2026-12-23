import CodexBFranjasTernarias

/- Codex B · Los tres levantamientos de un mismo resto deben estar
   presentes para hacer avanzar una entrada impar. -/
namespace CodexBEstiraPorTres
open CodexBFranjasTernarias
variable {x l i k : ℕ}

theorem triple (h : (estira i k x).testBit l=true) :
    ∃ q r, r<2^i ∧ l=3*(2^i*q+r) ∧ x.testBit (3*2^i*q+r)=true := by
  induction i generalizing k x with
  | zero =>
    rw [estira,Nat.testBit_and,Bool.and_eq_true] at h
    have b := bit_liston h.2
    refine ⟨l/3,0,by decide,by rw [pow_zero];omega,?_⟩
    rw [show 3*2^0*(l/3)+0=l by rw [pow_zero];omega]
    exact h.1
  | succ i ih =>
    let s := 2^i
    rw [estira,show (1:ℕ) <<< i=s by rw [Nat.shiftLeft_eq,one_mul]] at h
    obtain ⟨q,r,a,e,f⟩ := ih h
    change r<s at a
    change l=3*(s*q+r) at e
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at f
    let u := q/2
    rw [pow_succ']
    change ∃ d t, t<2*s ∧ l=3*(2*s*d+t) ∧ x.testBit (3*(2*s)*d+t)=true
    rcases (show q=2*u ∨ q=2*u+1 by unfold u;omega) with g|g
    · rw [g,show 3*2^i*(2*u)+r=6*s*u+r by unfold s;ring] at f
      rcases f with v|⟨_,h,b⟩
      · refine ⟨u,r,by omega,by rw [e,g];ring,?_⟩
        rw [show 3*(2*s)=6*s by ring]
        exact v.1
      cases eq_zero_or_pos u with
      | inl m => rw [m,mul_zero] at h;omega
      | inr m =>
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
        rw [hj,show 6*s*(j+1)+r-3*s=6*s*j+(3*s+r) by rw [mul_add,mul_one];omega] at b
        have t := banda (by omega : s≤6*s) (by omega : 3*s+r<6*s) b
        omega
    rw [g,show 3*2^i*(2*u+1)+r=6*s*u+(3*s+r) by unfold s;ring] at f
    rcases f with v|⟨⟨_,w⟩,_⟩
    · have t := banda (by omega : s≤6*s) (by omega : 3*s+r<6*s) v.2
      omega
    refine ⟨u,s+r,by omega,by rw [e,g];ring,?_⟩
    rw [show 3*(2*s)*u+(s+r)=6*s*u+(3*s+r)-2*s by rw [show 3*(2*s)=6*s by ring];omega]
    exact w

theorem lee_triple (a : l<3*2^i) (h : (estira i k x).testBit l=true) :
    ∃ r, l=3*r ∧ x.testBit r=true := by
  obtain ⟨q,r,u,e,v⟩ := triple h
  have b : q=0 := by
    by_contra! d
    have := Nat.mul_le_mul_left (2^i) (show 1≤q by omega)
    rw [mul_one] at this
    omega
  rw [b,mul_zero,zero_add] at e v
  exact ⟨r,e,v⟩

end CodexBEstiraPorTres
#print axioms CodexBEstiraPorTres.lee_triple
