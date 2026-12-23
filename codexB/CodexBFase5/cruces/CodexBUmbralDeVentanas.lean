import CodexBVentanaPorCortes

/- Codex B · Criterio suficiente para que la red de plazo D
   represente exactamente la igualdad identitaria del mapa clásico. -/
namespace CodexBUmbralDeVentanas
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBVentanaPorCortes (visto exacta misma)
open CodexBRedDePlazo (grupo)
open CodexBRedPorPrimerCorte (sigue)
open IgualdadIdentitaria (Identicos Collatz identicos_trans identicos_symm llega_a_1_iff)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {D x y z n i : ℕ}

def abarca (D : ℕ) := ∀ z, z%3≠0 → visto D z
def completa (D : ℕ) :=
  ∀ x y, viajero x → viajero y → (grupo D x y ↔ Identicos x y)
def unica (D : ℕ) := ∀ x y, viajero x → viajero y → grupo D x y

theorem impar (p : x%2=1) : T x%3≠0 := by
  rw [T]
  split <;> omega

theorem conserva (p : x%3≠0) : T x%3≠0 := by
  rw [T]
  split <;> omega

theorem despues (p : viajero x) (a : 0 < i) : iterar i x%3≠0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [sumar,iterar,iterar]
    cases i with
    | zero =>
      rw [iterar]
      have := CodexBNudoDeV.cuatro (en p)
      exact impar (by omega)
    | succ i => exact conserva (ih (by omega))

theorem sin_tope (a : abarca D) (p : viajero x) (n : ℕ) : sigue (visto D) x n := by
  intro i _
  by_cases l : i=0
  · obtain ⟨_,_,j,h,_⟩ := a 1 (by decide)
    exact ⟨x,p,i,by omega,rfl⟩
  exact a _ (despues p (by omega))

theorem suficiente (a : abarca D) : completa D := by
  intro x y p q
  refine ⟨misma,?_⟩
  intro h
  obtain ⟨i,j,f⟩ := (CodexBIdentidad.shortcut _ _).mp h
  exact (exacta p q).mpr ⟨_,⟨i,sin_tope a p i,f⟩,j,sin_tope a q j,rfl⟩

theorem unidad (x : ℕ) (p : 0<x) : ∃ i, iterar i x%3≠0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with g|g
    · obtain ⟨i,f⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨i+1,by rwa [iterar,T,ite_eq_left g]⟩
    exact ⟨1,by rw [iterar,iterar];exact impar g⟩

theorem representa (a : abarca D) (l : 0<x) : ∃ y, viajero y ∧ Identicos x y := by
  obtain ⟨i,f⟩ := unidad x l
  obtain ⟨y,p,j,_,e⟩ := a _ f
  exact ⟨y,p,(CodexBIdentidad.shortcut _ _).mpr ⟨i,j,e.symm⟩⟩

theorem equivale (a : abarca D) : unica D ↔ Collatz := by
  constructor
  · intro h x l
    obtain ⟨v,p,g⟩ := representa a (x:=x) l
    obtain ⟨w,q,e⟩ := representa a (x:=1) (by decide)
    exact (llega_a_1_iff x).mpr (identicos_trans g (identicos_trans
      (misma (h v w p q)) (identicos_symm e)))
  intro c x y p q
  apply (suficiente a x y p q).mpr
  have u := CodexBEncuentroDieciseis.grande p
  have v := CodexBEncuentroDieciseis.grande q
  exact identicos_trans ((llega_a_1_iff x).mp (c x (by omega)))
    (identicos_symm ((llega_a_1_iff y).mp (c y (by omega))))

end CodexBUmbralDeVentanas
#print axioms CodexBUmbralDeVentanas.sin_tope
#print axioms CodexBUmbralDeVentanas.suficiente
#print axioms CodexBUmbralDeVentanas.representa
#print axioms CodexBUmbralDeVentanas.equivale
