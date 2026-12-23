import CodexBExtremosUnicos

/- Codex B · Una lectura no vacía que acierte una sola vez da
   exactamente dos subfamilias normalizadas. El mismo índice
   recorre todos los pares. -/
namespace CodexBFilasDeLectura
open Salidas Reinicios CodexBArranque CodexBTextoDeUves CodexBFichaCorta
open CodexBUnionCorta CodexBCorteCatorce CodexBIntermedioNecesario Pieza
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z a b : ℕ} {L K : List Pieza} {d : Pieza}

def precio : Pieza → ℕ
  | una r _ => tritos r
  | dos r _ => CodexBNudoCorto.h r

def total : List Pieza → ℕ
  | [] => 0
  | d::L => precio d+total L

def tramo (L : List Pieza) : Ficha := ⟨14*largo L,total L,lee L⟩

theorem pieza_ok (h : enlace d x y) :
    Correcta (x%589824) (y%589824) ⟨14*paso d,precio d,enlace d⟩ := by
  cases d with
  | una r s =>
    rw [enlace] at h
    rw [h.1.2,h.2.1.2]
    exact correcta h.1.1 h.2.1.1 (necesario h)
  | dos r s =>
    rw [enlace] at h
    rw [h.1.2,h.2.1.2]
    exact fija.correcta h.1.1 h.2.1.1

theorem sencilla (d : Pieza) : tramo [d]=⟨14*paso d,precio d,enlace d⟩ := by
  have e : lee [d]=enlace d := funext fun x=>funext fun y=>propext (simple d x y)
  rw [tramo,e,largo,largo,total,total,add_zero,add_zero]

theorem une_tramos (d : Pieza) (L : List Pieza) :
    tramo (d::L)=une ⟨14*paso d,precio d,enlace d⟩ (tramo L) := by
  rw [tramo,tramo,une,total,largo,mul_add]
  rfl

theorem cadena (n : L≠[]) (h : lee L x y) :
    Cadena (x%589824) (y%589824) (tramo L) := by
  induction L generalizing x with
  | nil => contradiction
  | cons d L ih =>
    by_cases a : L=[]
    · subst L
      rw [sencilla]
      exact base (pieza_ok ((simple d _ _).mp h))
    obtain ⟨z,m,g⟩ := (show ∃ z, enlace d x z ∧ lee L z y by exact h)
    rw [une_tramos]
    exact compuesta (pieza_ok m) (ih a g)

theorem filas (n : L≠[]) (h : lee L x y) :
    ∃ u<2^(14*largo L), ∃ v<3^(total L), ∀ i j,
      lee L (P (x%589824) i) (P (y%589824) j) ↔
        ∃ k, i=u+2^(14*largo L)*k ∧ j=v+3^(total L)*k := by
  obtain ⟨u,v,i,j,p⟩ := exacta (cadena n h)
  exact ⟨u,i,v,j,p⟩

theorem descarta (n : L≠[]) (h : lee L x y) : CodexBCincoDescartes.Descarta y x :=
  (encuentro (cadena n h) h).2.1

end CodexBFilasDeLectura
#print axioms CodexBFilasDeLectura.cadena
#print axioms CodexBFilasDeLectura.filas
#print axioms CodexBFilasDeLectura.descarta
