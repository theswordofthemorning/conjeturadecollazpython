import CodexBUnaRupturaParaMuchosAnchos

/- Codex B · R276. Un ancho limpio significa que todos
   los restos de los k+1 primeros enteros módulo 2^k son
   diferentes. La fecha de ruptura da el siguiente ancho limpio. -/
namespace CodexBPrimerAnchoSinRepetidos
open Salidas (iterar)
open CodexBElRelojDeLasParidades (bits Distintos maximo fecha exacto paridad)
open CodexBUnaRupturaParaMuchosAnchos (Limpio Rompe directo primero tramo)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x t k n : ℕ}
set_option maxHeartbeats 1100000

def Separa (x k : ℕ) := ∀ i j, i<j → j≤k → iterar i x%2^k≠iterar j x%2^k

theorem restos : Separa x k ↔ Limpio (bits x) k := by
  simp only [Separa,Limpio,paridad,Nat.ModEq,ne_eq]

theorem distintos (h : Separa x k) (l : t≤k) : Distintos x t := by
  intro i j a b e
  exact h i j a (b.trans l) (by rw [e])

theorem reloj (p : Distintos x t) (c : 0<t) : Rompe (bits x) t (fecha x t t) :=
  fun _=>exacto p c le_rfl

theorem menor (p : Distintos x t) (c : 0<t) :
    IsLeast {k | t≤k ∧ Separa x k} (fecha x t t) := by
  simp only [restos]
  exact primero (reloj p c) (by unfold fecha;omega)

theorem alcanza : Distintos x t ↔ ∃ k, t≤k ∧ Separa x k := by
  constructor
  · intro p
    by_cases c : t=0
    · subst t
      exact ⟨0,le_rfl,fun _ _ _ _=>by omega⟩
    exact ⟨_,(menor p (Nat.pos_of_ne_zero c)).1⟩
  rintro ⟨_,l,h⟩
  exact distintos h l

theorem certificar (p : Distintos x t) (c : 0<t) : Distintos x (fecha x t t) :=
  distintos (menor p c).1.2 le_rfl

theorem unica {s : ℕ → ℕ} (a : Rompe s k n) (b : Rompe s k t) : n=t := by
  have h := (a n).symm.trans (b n)
  have e := (a t).symm.trans (b t)
  omega

theorem paso (p : Distintos x t) (c : 0<t) (a : t≤k) (b : k≤fecha x t t) :
    Distintos x k ∧ fecha x k k=fecha x t t := by
  have u := distintos (menor p c).1.2 b
  exact ⟨u,unica (reloj u (by omega)) (tramo (reloj p c) a b)⟩

theorem fija (p : Distintos x t) (c : 0<t) :
    fecha x (fecha x t t) (fecha x t t)=fecha x t t :=
  (paso p c (menor p c).1.1 le_rfl).2

theorem quieta (p : Distintos x t) (c : 0<t) :
    Separa x t ↔ fecha x t t=t :=
  ⟨fun a=>unica (reloj p c) (directo (restos.mp a)),fun e=>e ▸ (menor p c).1.2⟩

end CodexBPrimerAnchoSinRepetidos
#print axioms CodexBPrimerAnchoSinRepetidos.restos
#print axioms CodexBPrimerAnchoSinRepetidos.menor
#print axioms CodexBPrimerAnchoSinRepetidos.alcanza
#print axioms CodexBPrimerAnchoSinRepetidos.certificar
#print axioms CodexBPrimerAnchoSinRepetidos.paso
#print axioms CodexBPrimerAnchoSinRepetidos.fija
#print axioms CodexBPrimerAnchoSinRepetidos.quieta

