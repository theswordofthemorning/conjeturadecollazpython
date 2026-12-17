/- Existencia con parámetro arbitrariamente grande. Primero se levanta
   el residuo ternario. Se conserva al imponer los bits de la salida. -/
import EntrarBloques
namespace ParametrosCodigo
open EntrarBloques

theorem multiplo {a : Nat} (h : a%3≠0) (p : Nat) : ∃ d q, p+a*d=3*q := by
  have todos : p%3=0 ∨ (p+a)%3=0 ∨ (p+2*a)%3=0 := by
    rw [Nat.add_mod p a,Nat.add_mod p (2*a),Nat.mul_mod 2 a]
    rcases (show a%3=1 ∨ a%3=2 by omega) with r|r <;>
      rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with u|u|u <;> rw [r,u] <;> decide
  rcases todos with e|e|e
  · exact ⟨0,p/3,by omega⟩
  · exact ⟨1,(p+a)/3,by omega⟩
  exact ⟨2,(p+2*a)/3,by omega⟩

theorem tres {a : Nat} (h : a%3≠0) (b m j : Nat) :
    ∃ t p, m≤t ∧ a*t=b+3^j*p := by
  induction j with
  | zero =>
    have g : b≤a*(m+b) := Nat.le_trans (by omega : b≤m+b)
      (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨m+b,a*(m+b)-b,by omega,by rw [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ j ih =>
    obtain ⟨t,p,k,y⟩ := ih
    obtain ⟨d,q,z⟩ := multiplo h p
    refine ⟨t+3^j*d,q,by omega,?_⟩
    rw [Nat.mul_add,y,Nat.mul_left_comm a (3^j),Nat.add_assoc,
        ← Nat.mul_add,z,Nat.pow_succ,Nat.mul_assoc]

theorem dos {a b c l t p : Nat} (h : a*t=b+c*p) (z : 0<t)
    (k : (l*c)%2=1) (j : Nat) :
    ∃ y m u, t≤y ∧ a*y=b+c*m ∧ l*y=2^j*u+1 := by
  induction j with
  | zero =>
    have g : 0<l := by by_cases e : l=0; simp [e] at k; omega
    have w := Nat.mul_pos g z
    exact ⟨t,p,l*t-1,Nat.le_refl _,h,by rw [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ j ih =>
    obtain ⟨y,m,u,g,q,f⟩ := ih
    have r : ∃ d v, u+l*c*d=2*v := by
      by_cases e : u%2=0
      · exact ⟨0,u/2,by omega⟩
      exact ⟨1,(u+l*c)/2,by omega⟩
    obtain ⟨d,v,w⟩ := r
    refine ⟨y+c*(2^j*d),m+a*(2^j*d),v,by omega,?_,?_⟩
    · rw [Nat.mul_add a,q,Nat.mul_left_comm a c,Nat.mul_add c,Nat.add_assoc]
    rw [Nat.mul_add,f,← Nat.mul_assoc l c,Nat.mul_left_comm (l*c) (2^j),
        Nat.add_right_comm _ 1,← Nat.mul_add,w,Nat.pow_succ,Nat.mul_assoc]

theorem dosMod (n : Nat) : 2^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    omega

theorem progresion (k r M p₀ c : Nat) (g : r≤2) :
    ∃ p t v u, M≤p ∧ 8≤t ∧ Datos p r v (8^k*t) ∧
      3^(2*k+1)*t=4^(k+16)*u+1 ∧ ∃ m, p=p₀+3^c*m := by
  let a := 2^(r+1)*(4*8^k)
  let b := 3^r*(27*p₀+7)+2^(r+1)
  have j : a%3≠0 := by
    have y : a=2^(r+1+(2+3*k)) := by
      unfold a
      rw [Nat.pow_add 2 (r+1),Nat.pow_add 2 2,Nat.pow_mul]
    rw [y]
    exact dosMod _
  obtain ⟨t,m,h,y⟩ := tres j b (27*M+8) (r+3+c)
  have e : (3^(2*k+1)*3^(r+3+c))%2=1 := by
    rw [← Nat.pow_add,Nat.pow_mod]
    simp
  obtain ⟨x,n,u,l,q,f⟩ := dos y (by omega) e (2*(k+16))
  let p := p₀+3^c*n
  rw [Nat.pow_mul,show 2^2=4 by decide] at f
  have o : x≤8^k*x := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have i : 2^(r+1)*(4*(8^k*x))=3^r*7+2^(r+1)+3^r*27*p := by
    unfold a b at q
    rw [Nat.pow_add 3 (r+3),Nat.pow_add 3 r 3,Nat.mul_assoc (2^(r+1)),
      Nat.mul_assoc 4,Nat.mul_assoc (3^r*3^3),show 3^3=27 by decide] at q
    unfold p
    rw [Nat.mul_add (3^r*27)]
    rw [Nat.mul_add (3^r),← Nat.mul_assoc (3^r) 27] at q
    omega
  refine ⟨p,x,(27*p+7)/2^(r+1),u,?_,by omega,?_,f,n,rfl⟩
  · rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;> omega
  unfold Datos
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;> omega

theorem parametros (k r M : Nat) (g : r≤2) :
    ∃ p t v u, M≤p ∧ 8≤t ∧ Datos p r v (8^k*t) ∧
      3^(2*k+1)*t=4^(k+16)*u+1 := by
  obtain ⟨p,t,v,u,h,l,d,e,_⟩ := progresion k r M 0 0 g
  exact ⟨p,t,v,u,h,l,d,e⟩

end ParametrosCodigo
#print axioms ParametrosCodigo.tres
#print axioms ParametrosCodigo.dos
#print axioms ParametrosCodigo.parametros
