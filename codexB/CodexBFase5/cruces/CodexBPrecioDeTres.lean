import CodexBTarjeta

/- Codex B · La unicidad en C03 prohíbe toda visita de precio no
   mayor con un trito interno. La prueba no necesita una cota sobre
   el término inicial del visitante. -/
namespace CodexBPrecioDeTres
open Salidas Reinicios CodexBFormaReducida CodexBPendientesImpares
open CodexBTrazo CodexBRigidezPadres
variable {x y d e p j : ℕ}
attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem dos (a : x%589824∈QuinceMenos.pendientes)
    (t : iterar d y=iterar 16 x) (p : peso d y≤peso 16 x+2)
    (l : 2^d*3^(peso 16 x+2-peso d y)≤589824) :
    y=x ∧ 2^d*3^(peso 16 x+2-peso d y)=589824 := by
  apply unico a (by positivity) l
  rw [show 589824=2^16*9 by decide,exacta (by decide : Odd (9:ℕ))
    ((by decide : Odd (3:ℕ)).pow),forma,forma,Prod.mk.injEq]
  exact ⟨t.symm,by rw [←pow_add,Nat.add_sub_of_le p,pow_add];rfl⟩

theorem quita (p : 0<peso d y) :
    ∃ z i, i<d ∧ iterar i z=iterar d y ∧ peso i z+1=peso d y := by
  induction d generalizing y with
  | zero => rw [peso] at p;omega
  | succ d ih =>
    rw [iterar,peso]
    rw [peso] at p
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · obtain ⟨z,i,l,g,u⟩ := ih (y:=T y) (by omega)
      exact ⟨z,i,by omega,g,by omega⟩
    exact ⟨T y,d,by omega,rfl,by omega⟩

theorem tres (a : x%589824∈QuinceMenos.pendientes)
    (t : iterar d y=iterar 16 x) (p : peso d y≤peso 16 x+3)
    (l : 2^d*3^(peso 16 x+3-peso d y)≤1769472) :
    y=x ∧ 2^d*3^(peso 16 x+3-peso d y)=1769472 := by
  by_cases e : peso d y≤peso 16 x+2
  · rw [show peso 16 x+3-peso d y=peso 16 x+2-peso d y+1 by omega,pow_succ 3,
      ←mul_assoc] at l ⊢
    obtain ⟨u,v⟩ := dos a t e (by omega)
    exact ⟨u,by omega⟩
  rw [show peso 16 x+3-peso d y=0 by omega,pow_zero,mul_one] at l
  have r : d<21 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (lt_of_le_of_lt l (by decide))
  obtain ⟨z,i,u,f,h⟩ := quita (d:=d) (y:=y) (by omega)
  have v : 2^i<589824 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (by omega : i≤19)) (by decide)
  have g : 2^i*3^(peso 16 x+2-peso i z)=2^i := by
    rw [show peso 16 x+2-peso i z=0 by omega,pow_zero,mul_one]
  exact (v.ne (g.symm.trans (dos a (f.trans t) (by omega) (by omega)).2)).elim

theorem peso_padre (a : x%589824∈QuinceMenos.pendientes) : 11≤peso 16 x := by
  have g := List.all_eq_true.mp RamaImpar.completas _ a
  unfold RamaImpar.hoja at g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  have v := g.1
  have q := (alzar 16 (x%589824) (9*(x/589824))).2
  rw [←mul_assoc,show 2^16*9=589824 by decide,Nat.mod_add_div] at q
  omega

end CodexBPrecioDeTres
#print axioms CodexBPrecioDeTres.dos
#print axioms CodexBPrecioDeTres.quita
#print axioms CodexBPrecioDeTres.tres
#print axioms CodexBPrecioDeTres.peso_padre
