import CodexBEstiraPorTres

/- Codex B · Un bit marcado se explica por una visita anterior,
   por un predecesor par o por las tres clases del impar. -/
namespace CodexBDeUnaRonda
open CodexBFranjasTernarias
open CodexBEstiraPorTres
variable {x y a b K i j : ℕ}

theorem dobla (l : i<3*K) (s : 3*K≤2^a)
    (h : (junta a 0 ((x &&& uno (3*K)) ||| ((x &&& uno (3*K)) <<< (3*K)))).testBit i=true) :
    x.testBit ((2*i)%(3*K))=true := by
  have v := lee_par (l.trans_le s) h
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bit_uno] at v
  rcases v with ⟨p,u⟩|⟨p,u,_⟩
  · rwa [Nat.mod_eq_of_lt u]
  rw [Nat.mod_eq_sub_mod p,Nat.mod_eq_of_lt (by omega)]
  exact u

def tres (K x j : ℕ) :=
  x.testBit j=true ∧ x.testBit (K+j)=true ∧ x.testBit (2*K+j)=true

theorem impar (s : K≤2^b) (l : j<3*K)
    (h : ((estira b 0 (x &&& (x >>> K) &&& (x >>> (2*K)))) <<< 1).testBit j=true) :
    ∃ t, j=3*t+1 ∧ tres K x t := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨t,e,w⟩ := lee_triple (by omega : j-1<3*2^b) h.2
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at w
  exact ⟨t,by omega,w.1.1,w.1.2,w.2⟩

theorem camino (s : 3*K≤2^a) (u : K≤2^b)
    (h : (ronda a b K x).testBit i=true) :
    x.testBit i=true ∨ x.testBit ((2*i)%(3*K))=true ∨
      ∃ t, (2*i)%(3*K)=3*t+1 ∧ tres K x t := by
  unfold ronda at h
  dsimp only at h
  rw [Nat.testBit_and,Bool.and_eq_true,bit_uno,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ⟨p|p,l⟩
  · exact Or.inl p
  have f := dobla l s p
  rw [Nat.testBit_or,Bool.or_eq_true] at f
  exact Or.inr (f.imp_right (impar u (Nat.mod_lt _ (by omega))))

end CodexBDeUnaRonda
#print axioms CodexBDeUnaRonda.camino
