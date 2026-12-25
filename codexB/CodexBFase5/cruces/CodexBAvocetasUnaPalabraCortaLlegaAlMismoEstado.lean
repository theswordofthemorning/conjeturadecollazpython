import CodexBAvocetasSieteIdentidadesEnUnSoloOrigen

/- Codex B · R2122 · Avocetas. El efecto de una palabra desde un
estado concreto se reproduce con menos letras que estados. -/
namespace CodexBAvocetasUnaPalabraCortaLlegaAlMismoEstado

variable {E A : Type} [Fintype E]

theorem acorta (f : E → A → E) (x : E) (w : List A) :
    ∃v : List A,v.length < Fintype.card E ∧ v.foldl f x = w.foldl f x := by
  classical
  have existe : ∃n,∃u : List A,u.length = n ∧ u.foldl f x = w.foldl f x :=
    ⟨_,w,rfl,rfl⟩
  obtain ⟨u,hu,h⟩ := Nat.find_spec existe
  let visita (i : Fin (u.length+1)) := (u.take i.val).foldl f x
  have orden (i j : Fin (u.length+1)) (l : i.val < j.val) :
      visita i ≠ visita j := by
    intro e
    let v := u.take i.val ++ u.drop j.val
    have g : v.foldl f x = w.foldl f x := by
      change (u.take i.val).foldl f x = (u.take j.val).foldl f x at e
      unfold v
      rw [List.foldl_append,e,← List.foldl_append,List.take_append_drop,h]
    have k := Nat.find_min' existe (show ∃a : List A,a.length = v.length ∧
        a.foldl f x = w.foldl f x from ⟨v,rfl,g⟩)
    unfold v at k
    rw [List.length_append,List.length_take,List.length_drop] at k
    have t := j.isLt
    omega
  have iny : Function.Injective visita := by
    intro i j e
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (orden i j a e).elim
    · exact Fin.ext a
    · exact (orden j i a e.symm).elim
  have k := Fintype.card_le_of_injective visita iny
  rw [Fintype.card_fin] at k
  exact ⟨u,k,h⟩

end CodexBAvocetasUnaPalabraCortaLlegaAlMismoEstado
#print axioms CodexBAvocetasUnaPalabraCortaLlegaAlMismoEstado.acorta
