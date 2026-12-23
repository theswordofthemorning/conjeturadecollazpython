import CodexBSeparacionCorta
import CodexBDiezCertificado

/- Codex B · Las dos reglas de selección de enlace admiten
   la misma banda. El primer padre determina si el margen del
   extremo superior es diez o cinco. -/
namespace CodexBBandaCorta
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBDesfaseDiez CodexBSeparacionCorta
open CodexBFichaCorta CodexBListaCorta CodexBDosExcepciones CodexBDosPasosCortos
open CodexBUltimoBrazo CodexBUnionCorta
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y z u v a b c d l k : ℕ} {R : Regla} {L : List ℕ}

theorem breves (h : Breve r d k) (p : Cita r s d x y) :
    entra r x ∧ Banda d k x y (techo r) := by
  have m := p.1.2
  have v0 := p.2.2
  rw [V] at v0
  refine ⟨.inl (by rw [temprana];rw [Breve] at h;omega),uno p.2.2 (reloj h p.1),?_⟩
  have j : techo r=10 := by rw [techo,ite_eq_right (by rw [Breve] at h;omega)]
  rw [j]
  rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · have f := (cabecera14 (r:=x) (by omega)).2
    omega
  have f := (cabecera15 (r:=x) (by omega)).2
  omega

def Acepta (R : Regla) := ∀ {r s x y}, (R.elige r s).relacion x y →
  entra r x ∧ Banda (R.elige r s).bits (R.elige r s).tritos x y (techo r)

theorem por_puerta (p : CodexBNudoCorto.Nudo r s x y) :
    entra r x ∧ Banda 28 (CodexBNudoCorto.h r) x y (techo r) :=
  ⟨entra28 p,CodexBDesfaseDiez.regular p (CodexBDiezCertificado.todas p.1.1)⟩

theorem siempre : Acepta fija := fun p=>por_puerta p

theorem alterna : Acepta variable28 := by
  intro r s x y
  change (corta r s).relacion x y → entra r x ∧ Banda (corta r s).bits (corta r s).tritos x y (techo r)
  rw [corta];split
  · rename_i e
    exact fun p=>breves (.inl ⟨e.2,rfl,rfl⟩) p
  split
  · rename_i e
    exact fun p=>breves (.inr ⟨e.2,rfl,rfl⟩) p
  exact fun p=>por_puerta p

theorem une (p : Banda a b x y u) (q : Banda c d y z v) (w : v≤10) :
    Banda (a+c) (b+d) x z u := by
  unfold Banda
  rw [pow_add,pow_add]
  constructor
  · calc
      _ = 3^d*(3^b*(x+1)) := by ring
      _ < 3^d*(2^a*(y+1)) := Nat.mul_lt_mul_of_pos_left p.1 (by positivity)
      _ = 2^a*(3^d*(y+1)) := by ring
      _ < 2^a*(2^c*(z+1)) := Nat.mul_lt_mul_of_pos_left q.1 (by positivity)
      _ = _ := by ring
  calc
    _ = 2^a*(2^c*(z+10)) := by ring
    _ < 2^a*(3^d*(y+10)) := Nat.mul_lt_mul_of_pos_left
      (q.2.trans_le (Nat.mul_le_mul_left _ (by omega))) (by positivity)
    _ = 3^d*(2^a*(y+10)) := by ring
    _ < 3^d*(3^b*(x+u)) := Nat.mul_lt_mul_of_pos_left p.2 (by positivity)
    _ = _ := by ring

theorem lista (a : Acepta R) (p : (viaje R s r L).relacion x y) :
    entra r x ∧ Banda (viaje R s r L).bits (viaje R s r L).tritos x y (techo r) := by
  induction L generalizing x r with
  | nil => rw [viaje] at p ⊢;exact a p
  | cons t w ih =>
    rw [viaje] at p ⊢
    obtain ⟨z,g,h⟩ := p
    exact ⟨(a g).1,une (a g).2 (ih h).2 (by rw [techo];split <;> omega)⟩

end CodexBBandaCorta
#print axioms CodexBBandaCorta.breves
#print axioms CodexBBandaCorta.siempre
#print axioms CodexBBandaCorta.alterna
#print axioms CodexBBandaCorta.une
#print axioms CodexBBandaCorta.lista
