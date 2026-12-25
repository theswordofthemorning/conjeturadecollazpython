import CodexBAvocetasTreceVecinosParaDescartarElPrecio

/- Codex B · R2133 · Avocetas. Para excluir un reloj del rival
se recorta todo subárbol por encima de la mayor subida posible.
El árbol no usa pesos ni presupone que la conjetura sea cierta. -/
namespace CodexBAvocetasElArbolSeDetienePorAltura
open Salidas (iterar T sumar)
open CodexBAvocetasLasPrimerasImagenesMaximas (antes)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)

def visita (n : ℕ) : ℕ → ℕ → Bool
  | 0,z => decide (z<n)
  | k+1,z => decide (2^(k+1)*(z+1)≤3^(k+1)*n) &&
      (decide (z<n) || visita n k (2*z) ||
        (decide (z%3=2) && visita n k ((2*z-1)/3)))

variable {n k d x z H j : ℕ}

theorem cubre (l : x<n) (a : j≤k) (v : iterar j x=z) : visita n k z=true := by
  induction k generalizing j z with
  | zero =>
    rw [show j=0 by omega] at v
    change x=z at v
    exact decide_eq_true (v ▸ l)
  | succ k ih =>
    rw [visita,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true]
    refine ⟨decide_eq_true ?_,?_⟩
    · rw [←v]
      exact (antes (x:=x) a).trans (Nat.mul_le_mul_left _ l)
    cases j with
    | zero =>
      change x=z at v
      exact Or.inl (Or.inl (decide_eq_true (v ▸ l)))
    | succ j =>
      rw [sumar] at v
      change T (iterar j x)=z at v
      unfold T at v
      split at v
      · exact Or.inl (Or.inr (ih (by omega : j≤k) (by omega)))
      · exact Or.inr ⟨decide_eq_true (by omega),ih (by omega : j≤k) (by omega)⟩

theorem libre (a : visita n H (iterar d n)=false) : Libre n d H := by
  rintro i l ⟨x,b,v⟩
  exact Bool.false_ne_true (a.symm.trans (cubre b l v))

end CodexBAvocetasElArbolSeDetienePorAltura
#print axioms CodexBAvocetasElArbolSeDetienePorAltura.cubre
#print axioms CodexBAvocetasElArbolSeDetienePorAltura.libre
