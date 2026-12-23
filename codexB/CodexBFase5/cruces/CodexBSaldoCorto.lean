import CodexBDosPasosCortos
import CodexBFilaExactaV

/- Codex B · El coste del paso corto se lee también en el
   determinante. Se cancela el término aditivo por parejas.
   Una misma elección admite como mucho una casilla a cada lado. -/
namespace CodexBSaldoCorto
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBUltimoBrazo
open CodexBBalanzaV CodexBDosPasosCortos CodexBDosExcepciones
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s d k u x y z v w q : ℕ}

theorem mismo (p : En r x) (m : En r z) (b : d≤16) : x ≡ z [MOD 2^d] := by
  have e : x ≡ z [MOD 589824] := p.2.trans m.2.symm
  exact e.of_dvd ((Nat.pow_dvd_pow 2 b).trans (by decide))

theorem despues (p : En r x) (m : En r z)
    (g : iterar 16 x ≡ iterar 16 z [MOD 4096]) : x ≡ z [MOD 2^28] := by
  rw [origen p,origen m] at g ⊢
  have tr (t : ℕ) : iterar 16 (P r t)=iterar 16 r+3^(2+peso 16 r)*t :=
    (CodexBResiduoTrazo.avanza r 16 2 t).1
  rw [tr,tr] at g
  have h : x/589824 ≡ z/589824 [MOD 4096] :=
    Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow 12 (2+peso 16 r) (by decide : Nat.Coprime 2 3)) g.add_left_cancel'
  rw [P,P]
  exact Nat.ModEq.add_left _ ((h.mul_left' 589824).of_dvd (by decide))

theorem lineal (p : iterar d x=V y) (m : iterar d z=V w) (a : peso d x=k+1)
    (g : x ≡ z [MOD 2^d]) : Balance d k x y z w := by
  obtain ⟨i,j,t,l,b⟩ : ∃ i j t, x=t+2^d*i ∧ z=t+2^d*j :=
    ⟨x/2^d,z/2^d,x%2^d,(Nat.mod_add_div _ _).symm,by
      rw [show x%2^d=z%2^d from g,Nat.mod_add_div]⟩
  rw [l,(alzar _ _ _).2] at a
  rw [l,(alzar _ _ _).1,a,pow_succ',V] at p
  rw [b,(alzar _ _ _).1,a,pow_succ',V] at m
  rw [Balance,l,b]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  apply Nat.add_right_cancel (m:=2^d*(iterar d t+1))
  calc
    _ = 3*(3^k*t)+2^d*((iterar d t+3*3^k*i)+(3*w+1)) := by ring
    _ = 3*(3^k*t)+2^d*((iterar d t+3*3^k*j)+(3*y+1)) := by rw [p,m,add_comm (3*y+1)]
    _ = _ := by ring

theorem nudo (a : CodexBCincoPuertas.validaPuerta q (V s%27))
    (p : CodexBNudoCorto.Por r s q x y) (m : CodexBNudoCorto.Por r s q z w) :
    Balance 28 (CodexBNudoCorto.h r) x y z w := by
  apply lineal p.2.2.2 m.2.2.2 (CodexBPasoVeintiocho.pasos a p).1
  apply despues p.1 m.1
  obtain ⟨i,c⟩ := p.2.2.1
  obtain ⟨j,t⟩ := m.2.2.1
  rw [Nat.ModEq,c,t,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem breve (h : Breve r d k) (p : Cita r s d x y) (m : Cita r s d z w) :
    Balance d k x y z w :=
  lineal p.2.2 m.2.2 (reloj h p.1) (mismo p.1 m.1 (by rw [Breve] at h;omega))

end CodexBSaldoCorto
#print axioms CodexBSaldoCorto.despues
#print axioms CodexBSaldoCorto.lineal
#print axioms CodexBSaldoCorto.nudo
#print axioms CodexBSaldoCorto.breve
