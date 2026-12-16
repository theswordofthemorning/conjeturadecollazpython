/- Todo índice izquierdo l tiene un código elegido a lo sumo 2l
   en su propia componente, ya desde la fecha cero. -/
import InduccionImpares
namespace AnteriorImpar
open Salidas Copa VecinasPrefijo TerminalesHuella RedHuellas IndiceTerminal
open InduccionImpares

theorem menor {a b : Nat} (r : Ruta a b) (g : 0<a) : b≤a := by
  obtain ⟨_,h⟩ := r
  induction h with
  | fin => exact Nat.le_refl _
  | paso p _ ih =>
    obtain ⟨n,t,_⟩ := VecinasPrefijo.menor g p
    exact Nat.le_trans (ih n) (Nat.le_of_lt t)

theorem tercio {a b : Nat} (r : Ruta a b) (g : a%3≠0) (q : b%3=0) :
    3*b≤2*a := by
  obtain ⟨_,h⟩ := r
  induction h with
  | fin => omega
  | @paso a c n b p t ih =>
    obtain ⟨v,w,_⟩ := VecinasPrefijo.menor (by omega) p
    by_cases u : c%3=0
    · have := menor (a:=c) (b:=b) ⟨n,t⟩ v
      unfold Baja at p
      omega
    have := ih u q
    omega

theorem costo {s l j : Nat} (h : Hoja (6*l+1) s) (p : Indice s j) : j≤l := by
  have v := menor h.1 (by omega)
  rcases p.2.2 with rfl|rfl
  · obtain ⟨⟨n,t⟩,_⟩ := h
    generalize hg : 3*j = m at t
    cases t with
    | fin => omega
    | @paso _ b i _ r w =>
      have u : Ruta b m := ⟨i,w⟩
      have x := menor u (VecinasPrefijo.menor (by omega) r).1
      rcases r with r|r|r|r
      · omega
      · have := tercio u (by omega) (by omega)
        omega
      · omega
      · omega
  omega

theorem anterior {l L : Nat} (u : l<L) (H : Nat) :
    ∃ v, Elegido v ∧ v≤2*l ∧ Red L H (9*l+2) (origen v) := by
  obtain ⟨s,g⟩ := hay (a:=6*l+1) (by omega)
  have f := (cota (by omega : 0<6*l+1) (Classical.choose_spec g.1)).1
  obtain ⟨j,p⟩ := IndiceTerminal.existe f g.2
  have e := costo g p
  have q : j=0 ∨ Clases j := by
    by_cases h : s=1
    · have := p.2.2
      exact Or.inl (by omega)
    exact Or.inr ((dominio _).mp ⟨s,by omega,p⟩)
  have a : Baja (9*l+2) (6*l+1) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  refine ⟨codigo j,(clasificacion _).mpr ⟨j,q,rfl⟩,by unfold codigo; split <;> omega,?_⟩
  rw [valor]
  exact .unir (.hoja u (Or.inl rfl) ⟨0,Nat.zero_le _,FechasTerminales.paso a g⟩)
    (.vuelta (.hoja (by omega : j<L) (Or.inl rfl) ⟨0,Nat.zero_le _,IndiceTerminal.contiene p⟩))

theorem derecho {l L H v : Nat} (u : l<L) (w : 2*l<v)
    (p : ¬Menor v L H) : ¬Red L H (origen v) (9*l+2) := by
  obtain ⟨j,h,t,r⟩ := anterior u H
  exact fun q => p ⟨j,by omega,h,q.unir r⟩

#print axioms tercio
#print axioms costo
#print axioms anterior
#print axioms derecho
end AnteriorImpar
