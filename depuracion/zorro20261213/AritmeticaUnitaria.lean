/- Congruencias afines para las dos direcciones. Sólo potencias de 2 y 3. -/
import ParametrosCodigo
namespace AritmeticaUnitaria
variable {a k x y b r j : Nat}

theorem cancelarLe (c : Nat.Coprime k a) (h : x≤y)
    (e : (a*x+b)%k=(a*y+b)%k) : x%k=y%k := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨u,v,g⟩ := Nat.mod_eq_mod_iff.mp e
  rw [Nat.mul_add] at g
  have d : k ∣ a*z := by
    rw [show a*z=u*k-v*k by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  obtain ⟨t,rfl⟩ := c.dvd_of_dvd_mul_left d
  rw [Nat.add_mul_mod_self_left]

theorem cancelar (c : Nat.Coprime k a) :
    (a*x+b)%k=(a*y+b)%k ↔ x%k=y%k := by
  constructor
  · intro g
    rcases Nat.le_total x y with h|h
    · exact cancelarLe c h g
    exact (cancelarLe c h g.symm).symm
  intro h
  rw [Nat.add_mod,Nat.add_mod (a*y),Nat.mul_mod,Nat.mul_mod a y,h]

theorem dos {a : Nat} (h : a%2=1) (b j : Nat) :
    ∃ t p, a*t=b+2^j*p := by
  induction j with
  | zero =>
    have g := Nat.le_mul_of_pos_left b (by omega : 0<a)
    exact ⟨b,a*b-b,by rw [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ j ih =>
    obtain ⟨t,p,y⟩ := ih
    have f : ∃ d q, p+a*d=2*q := by
      by_cases z : p%2=0
      · exact ⟨0,p/2,by omega⟩
      exact ⟨1,(p+a)/2,by omega⟩
    obtain ⟨d,q,z⟩ := f
    refine ⟨t+2^j*d,q,?_⟩
    rw [Nat.mul_add,y,Nat.mul_left_comm a (2^j),Nat.add_assoc,
        ← Nat.mul_add,z,Nat.pow_succ,Nat.mul_assoc]

theorem dosTres (j r : Nat) : Nat.Coprime (2^j) (3^r) :=
  ((show Nat.Coprime 2 3 by decide).pow_left j).pow_right r

theorem binaria (r b c j : Nat) :
    ∃ x, ∀ u, (3^r*u+b)%2^j=c%2^j ↔ u%2^j=x%2^j := by
  have h : 3^r%2=1 := by rw [Nat.pow_mod]; simp
  have g := Nat.le_mul_of_pos_left b (Nat.pow_pos (by decide : 0<2) (n:=j))
  obtain ⟨x,p,f⟩ := dos h (c+2^j*b-b) j
  have e : (3^r*x+b)%2^j=c%2^j := by
    rw [show 3^r*x+b=c+2^j*(b+p) by rw [Nat.mul_add]; omega,
        Nat.add_mul_mod_self_left]
  exact ⟨x,fun _ => by rw [← e,cancelar (dosTres j r)]⟩

theorem ternaria (r c j : Nat) :
    ∃ x, ∀ u, 2^r*u%3^j=c%3^j ↔ u%3^j=x%3^j := by
  have h : 2^r%3≠0 := by
    intro e
    have p : Nat.Coprime 3 (2^r) := (show Nat.Coprime 3 2 by decide).pow_right _
    have := p.dvd_of_dvd_mul_left (n:=1) (by rw [Nat.mul_one]; exact Nat.dvd_of_mod_eq_zero e)
    exact (by decide : ¬3 ∣ 1) this
  obtain ⟨x,p,_,f⟩ := ParametrosCodigo.tres h c 0 j
  have e : 2^r*x%3^j=c%3^j := by rw [f,Nat.add_mul_mod_self_left]
  refine ⟨x,fun u => ?_⟩
  rw [← e]
  exact cancelar (b:=0) (dosTres r j).symm

end AritmeticaUnitaria
#print axioms AritmeticaUnitaria.cancelar
#print axioms AritmeticaUnitaria.binaria
#print axioms AritmeticaUnitaria.ternaria
