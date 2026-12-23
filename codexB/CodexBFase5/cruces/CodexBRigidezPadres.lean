import CodexBListaDeSocios

/- Codex B · En cada rama impar de C03 y en cada uno de los
   padres, la única progresión de paso positivo no mayor que el
   propio que se reúne con plazo acotado es ella misma. Se permite
   desplazar el primer término a cualquier altura del padre. -/
namespace CodexBRigidezPadres
open Salidas Reinicios RamaImpar CodexBFormaReducida CodexBReduccionClasica
open CodexBPendientesImpares CodexBTestigosEnRacha CodexBSeparacionImpar
attribute [local irreducible] iterar peso T QuinceMenos.pendientes
variable {x y B D k r s t : ℕ}

theorem centro (a : x%589824∈QuinceMenos.pendientes)
    (h : 2^(2+k)∣iterar 16 x+1) (p : 0<B) (l : B≤9*2^(18+k))
    (e : Acotada x (9*2^(18+k)) y B) : y=x ∧ B=9*2^(18+k) := by
  obtain ⟨d,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  rw [mul_comm 9] at e
  have g := (exacta (by decide : Odd (9:ℕ)) q).mp e
  have f (n : ℕ) : iterar d (y+2^d*b*n)=iterar (18+k) x+3^(peso (18+k) x+2)*n := by
    rw [←alinea g,mul_comm (2^(18+k)),(alzarNueve _ _ _).1]
  have v := presupuestoAfin l f 0
  simp only [mul_zero,add_zero] at v
  obtain ⟨e₁,e₂⟩ := (cerradaRatón a h).1 _ _ v
  subst y d
  rw [forma,forma,Prod.mk.injEq] at g
  have u : 9=b := Nat.mul_left_cancel (by positivity : 0<3^peso (18+k) x) g.2
  exact ⟨rfl,by rw [←u,mul_comm]⟩

theorem unico (a : x%589824∈QuinceMenos.pendientes)
    (p : 0<B) (l : B≤589824) (g : Acotada x 589824 y B) : y=x ∧ B=589824 := by
  have q : Odd (3^(peso 16 x+2) : ℕ) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨u,_,h⟩ := divide q (iterar 16 x+1) 2
  have z : 2^(2+0)∣iterar 16 (x+589824*u)+1 := by
    rw [show 589824=9*2^16 by decide,(alzarNueve _ _ _).1,add_right_comm]
    exact h
  have v : (x+589824*u)%589824∈QuinceMenos.pendientes := by
    rwa [Nat.add_mul_mod_self_left]
  have t : Acotada (x+589824*u) (9*2^(18+0)) (y+B*u) (B*4) := by
    obtain ⟨D,g⟩ := g
    refine ⟨D,fun n=>?_⟩
    rw [show x+589824*u+9*2^(18+0)*n=x+589824*(u+4*n) by ring,
        show y+B*u+B*4*n=y+B*(u+4*n) by ring]
    exact g _
  obtain ⟨s,r⟩ := centro v z (by positivity) (by omega) t
  have f : B=589824 := by omega
  rw [f] at s
  exact ⟨Nat.add_right_cancel s,f⟩

theorem acotada (p : 0<B) :
    Densa x 589824 y B ↔ Acotada x 589824 y B := by
  obtain ⟨d,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  rw [show 589824=2^16*9 by decide,reduce (by decide : Odd (9:ℕ)) q,
      exacta (by decide : Odd (9:ℕ)) q]

theorem padre (a : r∈QuinceMenos.pendientes) (u : ℕ) (p : 0<B) (l : B≤589824) :
    Densa (r+589824*u) 589824 y B ↔ y=r+589824*u ∧ B=589824 := by
  have h : (r+589824*u)%589824∈QuinceMenos.pendientes := by
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (CodexBTachaPadres.padres.2 r a).2]
  rw [acotada p]
  refine ⟨unico h p l,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨0,fun _=>⟨0,le_rfl,0,le_rfl,rfl⟩⟩

theorem distintos (a : r∈QuinceMenos.pendientes) (b : s∈QuinceMenos.pendientes)
    (u v : ℕ) :
    Clasica (r+589824*u) 589824 (s+589824*v) 589824 ↔ r=s ∧ u=v := by
  have h : Clasica (r+589824*u) 589824 (s+589824*v) 589824 ↔
      Acotada (r+589824*u) 589824 (s+589824*v) 589824 := by
    exact ⟨fun ⟨D,f⟩=>⟨D+1,fun n=>recorta (f n)⟩,fun ⟨D,f⟩=>⟨2*D,fun n=>alarga (f n)⟩⟩
  rw [h,←acotada (by decide : 0<589824),padre a u (by decide) le_rfl]
  have h₁ := (CodexBTachaPadres.padres.2 r a).2
  have h₂ := (CodexBTachaPadres.padres.2 s b).2
  omega

end CodexBRigidezPadres
#print axioms CodexBRigidezPadres.centro
#print axioms CodexBRigidezPadres.unico
#print axioms CodexBRigidezPadres.padre
#print axioms CodexBRigidezPadres.distintos
