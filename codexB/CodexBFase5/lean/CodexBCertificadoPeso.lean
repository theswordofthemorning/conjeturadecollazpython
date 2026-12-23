import CodexBOrdenPoda
import CodexBCuenta27

/- Codex B · Verificar el máximo de pasos impares en el árbol.
   Para justificar W < K basta una reserva de un trito en cada nodo. -/
namespace CodexBCertificadoPeso
open Salidas Reinicios CodexBInversasRectas CodexBRectas CodexBPesoArbol
open CodexBArbolCima
variable {b y W d i z : ℕ}

def verifica (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,y,W =>
    (decide (b<2*y) || verifica b d (2*y) W) &&
    (decide (y%3≠2 ∨ b<(2*y-1)/3) ||
      (decide (0<W) && verifica b d ((2*y-1)/3) (W-1)))

theorem valido (h : verifica b d y W=true) (q : iterar i z=y)
    (c : ∀ k< i, iterar k z≤b) : peso i z≤W := by
  induction d generalizing i y W with
  | zero => contradiction
  | succ d ih =>
    simp only [verifica,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => simp [peso]
    | succ i =>
      rw [CodexBVisita.paso] at q
      have a := c i (by omega)
      have f : ∀ k< i, iterar k z≤b := fun k w=>c k (by omega)
      rw [Cota.sumaPeso]
      have m : peso 1 (iterar i z) = iterar i z%2 := by simp [peso]
      rw [m]
      unfold T at q
      split at q
      · have v := ih (h.1.resolve_left (by omega)) (by omega) f
        omega
      obtain ⟨g,l⟩ := h.2.resolve_left (by omega)
      have v := ih l (by omega) f
      omega

theorem acota (h : verifica b d (b+1) W=true) : Acota b W :=
  fun e=>valido h e.1 e.2

end CodexBCertificadoPeso

#print axioms CodexBCertificadoPeso.acota
