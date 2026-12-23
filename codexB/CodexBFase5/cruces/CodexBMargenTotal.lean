import CodexBBrechaRelativa

/- Codex B · Separación de dos pasos cualesquiera de una forma.
   Se usa el número de impares del visitante de paso mayor.
   Los relojes de ambos visitantes quedan libres. -/
namespace CodexBMargenTotal
open CodexBBrechaRelativa
variable {w A B a b d e p q s r : ℕ}

theorem cuatro (q : ℕ) : 4≤escala q :=
  Nat.pow_le_pow_right (by decide : 0<2) (le_max_left 2 q)

theorem grande (l : e≤d) (v : 2^d*3^a<2^e*3^b) (q : ℕ) :
    2^e≤escala q*(2^e*3^b-2^d*3^a) := by
  have z : 2^e∣2^e*3^b-2^d*3^a :=
    Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 l) _)
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt v) z).trans
    (Nat.le_mul_of_pos_left _ (by have := cuatro q;omega))

theorem doble (l : d<e) (h : a≤b) (q : ℕ) :
    2^e≤escala q*(2^e*3^b-2^d*3^a) := by
  have t : 2*(2^d*3^a)≤2^e*3^b := by
    rw [←mul_assoc,←pow_succ']
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) (Nat.pow_le_pow_right (by decide) h)
  have a1 := Nat.le_mul_of_pos_right (2^e) (by positivity : 0<3^b)
  exact (show 2^e≤2*(2^e*3^b-2^d*3^a) by omega).trans
    (Nat.mul_le_mul_right _ (by have := cuatro q;omega))

theorem cruce (g : Vale w) (h : 0<s) (l : s≤q) (u : q≤w)
    (v : 2^d*3^(b+s)<2^(d+r)*3^b) :
    2^(d+r)≤escala q*(2^(d+r)*3^b-2^d*3^(b+s)) := by
  let m := 2^d*3^b
  have e1 : 2^d*3^(b+s)=m*3^s := by rw [pow_add];unfold m;ring
  have e2 : 2^(d+r)*3^b=m*2^r := by rw [pow_add];unfold m;ring
  rw [e1,e2] at v ⊢
  have f := g s h (l.trans u) r (Nat.lt_of_mul_lt_mul_left v)
  have t : escala s≤escala q := Nat.pow_le_pow_right (by decide) (by omega : max 2 s≤max 2 q)
  rw [←Nat.mul_sub, mul_left_comm (escala q)]
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0<3^b)).trans
    (e2.le.trans (Nat.mul_le_mul_left m (f.trans (Nat.mul_le_mul_right _ t))))

theorem brecha (g : Vale w) (u : q≤w) (v : 2^d*3^(w-p)<2^e*3^(w-q)) :
    2^e≤escala q*(2^e*3^(w-q)-2^d*3^(w-p)) := by
  rcases le_or_gt e d with l|l
  · exact grande l v q
  rcases le_or_gt (w-p) (w-q) with h|h
  · exact doble l h q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l.le
  obtain ⟨s,t⟩ := Nat.exists_eq_add_of_le h.le
  rw [t] at v ⊢
  exact cruce g (by omega) (by omega) u v

theorem cubre (h : q≤e) (l : q≤w) (z : B=2^e*3^(w-q))
    (u : 2^e≤escala q*(B-A)) :
    3^w*2^(e-q)≤B+3^w*(B-A) := by
  rcases Nat.eq_zero_or_pos q with k|k
  · subst q
    rw [Nat.sub_zero] at z
    rw [Nat.sub_zero,mul_comm,←z]
    omega
  have c : 2^e=2^q*2^(e-q) := by rw [←pow_add,Nat.add_sub_of_le h]
  rcases show q=1 ∨ 2≤q by omega with r|r
  · subst q
    rw [show escala 1=4 by decide] at u
    have g := Nat.mul_le_mul_right (3^(w-1)) u
    rw [←z,mul_assoc 4,mul_comm (B-A)] at g
    have f : 3^w=3*3^(w-1) := by rw [←pow_succ',Nat.sub_add_cancel l]
    have v : 2*(3^w*2^(e-1))=3*B := by rw [z,c,f];ring
    rw [f] at v ⊢
    linarith only [v,g,Nat.zero_le (3^(w-1)*(B-A))]
  rw [escala,max_eq_right r] at u
  have s : 2^(e-q)≤B-A := Nat.le_of_mul_le_mul_left (c.ge.trans u) (by positivity)
  exact (Nat.mul_le_mul_left _ s).trans (Nat.le_add_left _ _)

end CodexBMargenTotal
#print axioms CodexBMargenTotal.grande
#print axioms CodexBMargenTotal.doble
#print axioms CodexBMargenTotal.cruce
#print axioms CodexBMargenTotal.brecha
#print axioms CodexBMargenTotal.cubre

