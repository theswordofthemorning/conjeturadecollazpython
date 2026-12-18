import QuinceMenos

/-! Un testigo nuevo en una cifra ternaria cubre la progresión completa.
El lado izquierdo entra por el propio valor, el derecho por su visitante. -/
namespace Exceso
open Salidas Reinicios IgualdadIdentitaria
set_option maxHeartbeats 5000000

-- padre, presupuesto adicional de t, lado (0 centro, 1 derecha),
-- resto de t, representante del origen, candidato, reloj y destino.
abbrev Fila := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
def bien (p : Fila) : Bool :=
  let (a,q,s,t,n,m,j,v) := p
  let z := iterar 16 n
  decide (a < 589824 ∧ s ≤ 1 ∧ t < 3^q ∧ n=a+589824*t ∧ 0<m ∧ m<n ∧
     2^j < 589824*3^q ∧ peso 16 n=11 ∧ z%3=2 ∧ 5≤z ∧ z<3*n ∧
     peso j m=13+q+s ∧ iterar j m=v ∧ v=3^s*z+2*s)

theorem alzar_fila {a q s t n m j v : Nat} (h : bien (a,q,s,t,n,m,j,v)=true) (u : Nat) :
    let p := a+589824*(t+3^q*u)
    let x := m+2^j*u
    let z := iterar 16 p
    0<x ∧ x<p ∧ 5≤z ∧ z<3*p ∧ z%3=2 ∧ iterar j x=3^s*z+2*s := by
  unfold bien at h
  dsimp only at h ⊢
  obtain ⟨_,_,_,hn,hm,hmn,hp,hw,hc,hz,ht,hy,hv,he⟩ := of_decide_eq_true h
  have b : a+589824*(t+3^q*u)=n+2^16*(9*(3^q*u)) := by
    rw [hn,Nat.mul_add 589824]
    omega
  have d := Nat.mul_le_mul_right u (Nat.le_of_lt hp)
  rw [Nat.mul_assoc] at d
  have c : iterar 16 (a+589824*(t+3^q*u)) = iterar 16 n+1594323*(3^q*u) := by
    rw [b,(alzar _ _ _).1,hw]
    omega
  rw [c]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  have g : 3^(13+q+s)*u=3^s*(1594323*(3^q*u)) := by
    rw [Nat.add_comm (13+q),Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
  rw [(alzar _ _ _).1,hy,hv,he,g,Nat.mul_add (3^s)]
  omega

theorem retiro_parcial {a q s t n m j v : Nat} (h : bien (a,q,s,t,n,m,j,v)=true) (u : Nat) :
    let p := a+589824*(t+3^q*u)
    ∃ l, 0<l ∧ l<p ∧ Identicos p l := by
  have c := alzar_fila h u
  unfold bien at h
  dsimp only at h c ⊢
  have hs := (of_decide_eq_true h).2.1
  obtain ⟨hp,hl,hz,ht,hc,he⟩ := c
  rcases (show s=0 ∨ s=1 by omega) with h|h
  · subst s
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at he
    exact ⟨_,hp,hl,QuinceMenos.encuentro he.symm⟩
  · subst s
    simp only [Nat.pow_one,Nat.mul_one] at he
    let z := iterar 16 (a+589824*(t+3^q*u))
    exact QuinceMenos.par (l:=z/3) (i:=0) (j:=j) (a:=z/3+1)
      (by unfold z; omega) ⟨hp,hl⟩ (by unfold z; omega) rfl (by unfold z; omega)

#print axioms alzar_fila
#print axioms retiro_parcial
end Exceso
