import CodexBRedesEn31483

/- Codex B · En el tramo ascendente sólo hay dos direcciones.
   Si el índice tiene resto cero, también falta la entrada. -/
namespace CodexBPasoEn31483
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBRedesEn31483 CodexBAislamiento31483
attribute [local irreducible] iterar T QuinceMenos.pendientes
variable {n m y i j : ℕ}

theorem llega (l : borde n) (q : viajero y) (u : i≤16)
    (e : iterar i (A n) = iterar 17 y) :
    i=0 ∧ n ≡ 52923 [MOD 177147] ∧ ∃ m, y=A m ∧ G m=A n := by
  rcases l with a|a
  · exact False.elim (ninguna q a u e)
  obtain ⟨g,v⟩ := anterior q a u e
  have d : y=A (y/1179648) := by rw [A,←v,Nat.mod_add_div]
  rw [g,iterar,d,pasoA] at e
  exact ⟨g,a,_,d,e.symm⟩

theorem vecinos (l : borde n) (p : paso (A n) y) :
    y=A n ∨ y=G n ∨ (n ≡ 52923 [MOD 177147] ∧ ∃ m, y=A m ∧ G m=A n) := by
  rcases p with t|t
  · have q := t.2.1
    rcases extremos t with ⟨i,u,e⟩|⟨j,v,e⟩
    · by_cases a : i=17
      · rw [a,pasoA] at e
        exact .inl ((sale q (by decide : 17≤17) e.symm).resolve_left (by omega)).2
      exact .inr (.inr (llega l q (by omega) e).2)
    rw [pasoA] at e
    exact (sale q v e).elim (fun h=>.inr (.inl h.2)) fun h=>.inl h.2
  exact .inl (aislado l t)

theorem sin_16 (l : borde n) (p : CodexBEncuentroDieciseis.tocan (A n) y) : y=A n := by
  obtain ⟨_,q,i,u,j,v,e⟩ := p
  rcases lt_or_ge i j with h|h
  · have t := continua e (17-j)
    rw [Nat.add_sub_of_le (by omega : j≤17)] at t
    have a := (llega l q (by omega) t).1
    omega
  have t := continua e.symm (17-i)
  rw [Nat.add_sub_of_le (by omega : i≤17),pasoA] at t
  exact ((sale q (by omega) t).resolve_left (by omega)).2

theorem aislado_16 (l : borde n) (p : CodexBEncuentroDieciseis.misma (A n) y) : y=A n := by
  have h {x z : ℕ} (t : CodexBEncuentroDieciseis.misma x z) : x=A n ↔ z=A n := by
    induction t with
    | rel x z a =>
      constructor
      · rintro rfl
        exact sin_16 l a
      rintro rfl
      exact sin_16 l (CodexBEncuentroDieciseis.intercambia a)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih2 => exact ih.trans ih2
  exact (h p).mp rfl

theorem para (q : n ≡ 0 [MOD 131072]) : ¬viajero (G n) := by
  intro h
  unfold Nat.ModEq at q
  rw [viajero,show G n%589824=42553 by rw [G];omega] at h
  exact posiciones.2.2 h

theorem viajero_paso (h : paso (A n) y) : viajero y := by
  rcases h with h|h
  · exact h.2.1
  obtain ⟨z,i,j,f,g⟩ := h
  have a : viajero z := by
    rcases CodexBRutaAbierta.primera f with ⟨d,_⟩|⟨p,_,_,_,t,_⟩
    · rw [←d]; exact enA _
    exact False.elim (sin_salida n p t)
  rcases CodexBRutaAbierta.primera g with ⟨d,_⟩|⟨p,_,_,_,t,_⟩
  · rwa [d]
  have o {r} (u : CodexBNudoDeV.En r y) : viajero y := by
    rw [viajero,u.2];exact u.1
  cases p with
  | una _ _ => exact o t.1
  | dos _ _ => exact o t.1

end CodexBPasoEn31483
#print axioms CodexBPasoEn31483.vecinos
#print axioms CodexBPasoEn31483.aislado_16
#print axioms CodexBPasoEn31483.para
