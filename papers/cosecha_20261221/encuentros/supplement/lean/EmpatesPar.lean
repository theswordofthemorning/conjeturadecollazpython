import SustituirPar

/- Para cada peso final exacto se estima la pérdida por un visitante,
   permitido cualquier umbral inferior que sólo dependa de la fecha. -/
namespace PrefijosPar
open Set
variable {n : ℕ}

def empates (f : Cambio n) (b : Serie) (g w : ℤ) :=
  {x : Serie | Admitido n b x ∧ x n = w ∧ ∃ j, j≤n ∧ brecha f g x j=0}

def superiores (n : ℕ) (b : Serie) (v : ℤ) :=
  {x : Serie | Admitido n b x ∧ v ≤ x n}

theorem perdidas (f : Cambio n) (b : Serie) (g w : ℤ) :
    (empates f b g w).ncard ≤ (superiores n b (w+g)).ncard := by
  classical
  let E := empates f b g w
  have dato : ∀ x ∈ E, Nonempty (Corte f g x) :=
    fun x h => localiza f g x h.2.2
  let tramo (x : Serie) (h : x∈E) := Classical.choice (dato x h)
  let cambiar (x : Serie) := if h : x∈E then injerto (tramo x h) else x
  have fijo (x : Serie) (h : x∈E) : cambiar x = injerto (tramo x h) := by
    simp [cambiar,h]
  refine Set.ncard_le_ncard_of_injOn cambiar ?_ ?_ ?_
  · intro x h
    rw [fijo x h]
    refine ⟨nueva _ h.1,?_⟩
    rw [←h.2.1]
    exact mayor _ h.1.1
  · intro x hx y hy e
    rw [fijo x hx,fijo y hy] at e
    exact recupera _ hx.1.1 hy.1.1 (hx.2.1.trans hy.2.1.symm) e
  · exact (finitos n).subset (fun _ h => h.1.1)

#print axioms PrefijosPar.perdidas
end PrefijosPar
