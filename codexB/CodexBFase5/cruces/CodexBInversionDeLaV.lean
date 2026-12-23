import CodexBBrazosLargos

/- Codex B · Dos pendientes tan próximas que el último +1 de
   una V invierte el orden físico de dos bloques de ramas. -/
namespace CodexBInversionDeLaV
open Salidas (iterar T)
open Reinicios (peso)
open CodexBBrazosLargos (Brazo)
open CodexBDosPotencias (cerca)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a b y z u v h p q C i j L : ℕ}
set_option maxHeartbeats 3200000

def Ajuste (y i j p q : ℕ) :=
  2^j*3^(p+1) < 2^i*3^q ∧ 3*y*(2^i*3^q)<(3*y+1)*(2^j*3^(p+1))

theorem existe (e : 0<y) (W : ℕ) :
    ∃ i j, ∃ p≥W, ∃ q≥W, Ajuste y i j p q := by
  obtain ⟨r,d,_,_,t,s,v⟩ := cerca (by omega : 0<3*y)
  have a : 0<3^(W+1) := by positivity
  rcases lt_or_gt_of_ne v with l|l
  · refine ⟨d,0,W+r,by omega,W+1,by omega,?_⟩
    rw [Ajuste,pow_zero,one_mul,show W+r+1=r+(W+1) by omega,pow_add 3 r,
      ←mul_assoc (3*y) (2^d),←mul_assoc (3*y+1) (3^r)]
    exact ⟨Nat.mul_lt_mul_of_pos_right l a,Nat.mul_lt_mul_of_pos_right s a⟩
  refine ⟨0,d,W,le_rfl,r+(W+1),by omega,?_⟩
  rw [Ajuste,pow_zero,one_mul,pow_add 3 r,←mul_assoc (3*y) (3^r),←mul_assoc (3*y+1) (2^d)]
  exact ⟨Nat.mul_lt_mul_of_pos_right l a,Nat.mul_lt_mul_of_pos_right t a⟩

theorem escala (g : Ajuste y i j p q) (h : ℕ) :
    2^(h+j+1)*3^(p+1)<2^(h+i+1)*3^q := by
  rw [pow_succ' 2 (h+j),pow_succ' 2 (h+i),pow_add 2 h j,pow_add 2 h i]
  simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_left g.1
    (by positivity : 0<2*2^h)

theorem invierte (t : Ajuste y i j p q)
    (w : 2*z=3*y+1) (f : CodexBTrazo.Trazo (h+i) p a y)
    (g : Brazo (h+j+1) q C b z)
    (l : 3^(p+1)*3^q*(C+L) ≤ 2^h) :
    a+L<b := by
  by_contra! e
  have u := BasesPadres.cota (h+i) a
  rw [f.1,f.2] at u
  have r := Nat.mul_le_mul_left (2^h) (show 3*y*(2^i*3^q)+1≤(3*y+1)*(2^j*3^(p+1))
    from t.2)
  rw [mul_add,mul_one] at r
  apply (lt_irrefl (2^h*((3*y+1)*(2^j*3^(p+1)))))
  calc
    _ = 3^(p+1)*(2^(h+j+1)*z) := by rw [←w,pow_succ',pow_add];ring
    _ < 3^(p+1)*(3^q*(b+C)) := Nat.mul_lt_mul_of_pos_left g.inferior (by positivity)
    _ ≤ 3^(p+1)*(3^q*(a+L+C)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right e _))
    _ = (3*3^q)*(3^p*a)+3^(p+1)*3^q*(C+L) := by rw [pow_succ'];ring
    _ ≤ (3*3^q)*(2^(h+i)*y)+2^h := Nat.add_le_add (Nat.mul_le_mul_left _ u) l
    _ = 2^h*(3*y*(2^i*3^q))+2^h := by rw [pow_add];ring
    _ ≤ _ := r

end CodexBInversionDeLaV
#print axioms CodexBInversionDeLaV.existe
#print axioms CodexBInversionDeLaV.escala
#print axioms CodexBInversionDeLaV.invierte
