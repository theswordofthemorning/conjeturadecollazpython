import CodexBCancelarV

/- Codex B · Las listas sin V para todo plazo solo pueden usar
   puntos de ciclos o tramos de caminos sin repeticiones. Dentro de
   una clase de fuga, sus orígenes son comparables por alcance. -/
namespace CodexBCancelarTotal
open Salidas CodexBEntrada CodexBIdentidad CodexBCancelarV IgualdadIdentitaria Finset
variable {x y d i j z : ℕ} {s t : Finset ℕ}

theorem periodos (p : Periodico x) (q : Periodico y)
    (e : iterar i x=iterar i y) : x=y := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [CodexBVisita.paso,CodexBVisita.paso] at e
    exact ih (inyectivo (despues p _) (despues q _) e)

theorem bucle (p : ∀ x∈s, Periodico x) : Total s := by
  intro d x h y g i j _ e
  rw [add_comm,sumar] at e
  exact periodos (p x h) (despues (p y g) j) e

theorem exige (p : Total s) (u : x∈s) (t : Repite x) : Periodico x := by
  obtain ⟨d,k,e⟩ := t
  rw [←sumar] at e
  exact ⟨k,(p (d+(k+1)) _ u _ u d (k+1) le_rfl e.symm).symm⟩

theorem una (x : ℕ) : Total {x} ↔ (Repite x → Periodico x) := by
  refine ⟨fun p=>exige p (mem_singleton_self _),?_⟩
  intro h d u p v g i j _ e
  rw [mem_singleton] at p g
  subst u v
  by_cases t : Repite x
  · rw [add_comm,sumar] at e
    exact periodos (h t) (despues (h t) j) e
  have a : i=i+j := fuga.mp t e
  rw [show j=0 by omega,iterar]

theorem menor (p : Total s) (q : t⊆s) : Total t :=
  fun d=>reduce (p d) q le_rfl

theorem camino (p : Total s) (h : x∈s) (g : y∈s) (e : Identicos x y) :
    (∃ i, iterar i x=y) ∨ (∃ i, iterar i y=x) := by
  obtain ⟨i,j,l⟩ := (shortcut x y).mp e
  rcases le_total i j with f|f
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le f
    exact .inr ⟨r,(p _ _ h _ g i r le_rfl l).symm⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le f
  exact .inl ⟨r,(p _ _ g _ h j r le_rfl l.symm).symm⟩

theorem desde (p : ¬Repite x) (h : ∀ z∈s, ∃ i, iterar i x=z) : Total s := by
  intro d u a v b i j _ e
  obtain ⟨c,rfl⟩ := h _ a
  obtain ⟨k,rfl⟩ := h _ b
  rw [←sumar,←sumar] at e
  have l : c+i=k+(i+j) := fuga.mp p e
  rw [←sumar,show k+j=c by omega]

theorem une (p : Total s) (q : Total t)
    (r : ∀ x∈s, ∀ y∈t, ¬Identicos x y) : Total (s∪t) := by
  intro d x h y g i j l e
  have m := (shortcut _ _).mpr ⟨i,i+j,e⟩
  rcases mem_union.mp h with a|a <;> rcases mem_union.mp g with b|b
  · exact p d _ a _ b _ _ l e
  · exact absurd m (r _ a _ b)
  · exact absurd (identicos_symm m) (r _ b _ a)
  exact q d _ a _ b _ _ l e

theorem uno : Periodico 1 := ⟨1,by decide⟩
theorem dos : Periodico 2 := ⟨1,by decide⟩

theorem solo (p : Total s) (g : x∈s) (h : Identicos x 1) : x≤2 := by
  have v := exige p g ((clase h).mpr ⟨0,uno⟩)
  obtain ⟨i,e⟩ := llega v (identicos_symm h)
  exact e ▸ CodexBTestUves.dos i

theorem impar (v : 0<x) : ∃ d, iterar d x%2=1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases u : x%2=1
    · exact ⟨0,u⟩
    have d : T x=x/2 := by unfold T;split <;> omega
    obtain ⟨k,c⟩ := ih (T x) (by omega) (by omega)
    exact ⟨k+1,c⟩

theorem ajeno (h : ¬Collatz) :
    ∃ x, 2<x ∧ x%2=1 ∧ ¬Identicos x 1 ∧ Total {x} := by
  unfold Collatz at h
  push Not at h
  obtain ⟨a,v,g⟩ := h
  have n : ¬Identicos a 1 := mt (llega_a_1_iff _).mpr g
  have f : ∃ i, Repite a → Periodico (iterar i a) := by
    by_cases e : Repite a
    · obtain ⟨i,r⟩ := e
      exact ⟨i,fun _=>r⟩
    exact ⟨0,fun u=>False.elim (e u)⟩
  obtain ⟨i,p⟩ := f
  obtain ⟨j,t⟩ := impar (BasesPadres.positivo i _ v)
  let y := iterar j (iterar i a)
  have e : Identicos a y := identicos_trans (QuinceMenos.adelante i a)
    (QuinceMenos.adelante j (iterar i a))
  have r : ¬Identicos y 1 := fun s=>n (identicos_trans e s)
  have l : 2<y := by
    by_contra! u
    change y%2=1 at t
    apply r
    rw [show y=1 by omega]
    exact identicos_refl _
  exact ⟨y,l,t,r,(una y).mpr (fun b=>despues (p ((clase e).mpr b)) j)⟩

end CodexBCancelarTotal

#print axioms CodexBCancelarTotal.una
#print axioms CodexBCancelarTotal.camino
#print axioms CodexBCancelarTotal.desde
#print axioms CodexBCancelarTotal.solo
#print axioms CodexBCancelarTotal.ajeno

