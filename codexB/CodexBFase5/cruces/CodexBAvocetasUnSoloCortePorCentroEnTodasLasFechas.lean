import CodexBPermanentePrecio
import CodexBAvocetasSetentaYNueveParaLosReciprocos

/- Codex B · R2157 · Avocetas. Al cortar una inversión en los
impares fijados, cada centro determina el origen permanente, el
número de tritos y la diferencia de relojes aun cambiando de fecha. -/
namespace CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas
open Salidas (iterar sumar)
open Reinicios (peso)
open Cota (sumaPeso)
open CodexBPermanentePrecio (Permanente escapa)

attribute [local irreducible] Salidas.iterar Reinicios.peso

def Corte (x c j d u : ℕ) :=
  iterar d c=iterar j x ∧ peso d c=peso j x+u

variable {x y c j k d e u v : ℕ}

theorem disjuntos (a : Permanente x) (b : Permanente y)
    (h : iterar j x=iterar k y) : x=y := by
  have f := a.2 j
  have g := b.2 k
  by_contra p
  rcases lt_trichotomy (2^k*3^peso j x) (2^j*3^peso k y) with l|l|l
  · exact f ⟨y,k,b.1,h.symm,Or.inl l⟩
  · rcases lt_or_gt_of_ne p with t|t
    · exact g ⟨x,j,a.1,h,Or.inr ⟨l.symm,t⟩⟩
    exact f ⟨y,k,b.1,h.symm,Or.inr ⟨l,t⟩⟩
  exact g ⟨x,j,a.1,h,Or.inl l⟩

theorem prolonga (h : Corte x c j d u) (t : ℕ) :
    Corte x c (j+t) (d+t) u := by
  obtain ⟨a,b⟩ := h
  constructor
  · rw [sumar,a,sumar]
  rw [sumaPeso,sumaPeso,a,b]
  omega

theorem propio (a : Function.Injective (fun i=>iterar i x))
    (h : Corte x c j d u) (z : Corte x c k e v) :
    d+k=e+j ∧ u=v := by
  have r := prolonga h e
  have t := prolonga z d
  rw [Nat.add_comm e d] at t
  have m : j+e=k+d := a (r.1.symm.trans t.1)
  have f := r.2.symm.trans t.2
  rw [m] at f
  omega

theorem unico (a : Permanente x) (b : Permanente y)
    (h : Corte x c j d u) (z : Corte y c k e v) :
    x=y ∧ u=v ∧ d+k=e+j := by
  have r := prolonga h e
  have t := prolonga z d
  rw [Nat.add_comm e d] at t
  have p := disjuntos a b (r.1.symm.trans t.1)
  subst y
  obtain ⟨l,w⟩ := propio (escapa a) h z
  exact ⟨rfl,w,l⟩

end CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas
#print axioms CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas.disjuntos
#print axioms CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas.prolonga
#print axioms CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas.propio
#print axioms CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas.unico
