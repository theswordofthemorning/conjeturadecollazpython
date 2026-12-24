import CodexBAvocetasCuantasNacen

/- Codex B · R692 · Avocetas. Para toda la familia de escalas k, dos pruebas bastan por columna. Sus éxitos se inyectan en las dos listas de antecedentes. -/
namespace CodexBAvocetasColumnasVisibles
open Finset
open Salidas (iterar)
open CodexBAvocetasFilaDeUves
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasDosBordes
open CodexBAvocetasTodasLasExcepciones (refleja)
open CodexBAvocetasDosArboles (mas reflejo)
open CodexBAvocetasConteoDeUnidades (unidades pertenece)
open scoped Classical
attribute [local irreducible] Salidas.iterar CodexBAvocetasReflejo.retro

def Visible (d i : ℕ) := Ventana d i 0 ∨ Ventana d i 1
noncomputable def vistas (d : ℕ) := (range (2^d)).filter (Visible d)
noncomputable def izquierdas (d : ℕ) := (range (2^d)).filter fun i=>iterar (d+1) (V i)=1
noncomputable def derechas (d : ℕ) := (range (2^d)).filter fun i=>Derecha d (2^d-1-i)

variable {i j d : ℕ}

theorem alternativas (l : i<2^d) : Visible d i ↔ iterar (d+1) (V i)=1 ∨ Derecha d (2^d-1-i) := by
  rw [Visible,explicacion (refleja l),explicacion (refleja l),←visita]
  simp only [one_ne_zero,false_and,or_false,true_and]
  tauto

theorem dos (l : i<2^d) : Visible d i ↔ ∃ k, Ventana d i k := by
  constructor
  · rintro (u|v)
    · exact ⟨0,u⟩
    exact ⟨1,v⟩
  rintro ⟨k,g⟩
  rw [alternativas l]
  exact ((explicacion (refleja l) _).mp g).imp (fun t=>((reloj ..).mp t).1) And.right

theorem separadas (d : ℕ) : (vistas d).card=(izquierdas d).card+(derechas d).card := by
  have e : vistas d=izquierdas d ∪ derechas d := by
    ext i
    simp only [vistas,izquierdas,derechas,mem_filter,mem_range,mem_union]
    by_cases l : i<2^d
    · rw [alternativas l];tauto
    tauto
  rw [e]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro i a b
  have h := mem_filter.mp a
  exact excluyentes (refleja (mem_range.mp h.1)) (mem_filter.mp b).2.1 h.2

theorem primera (d : ℕ) : (izquierdas d).card≤(unidades true (d+1) 1).card := by
  apply Finset.card_le_card_of_injOn V
  · intro i h
    exact (pertenece ..).mpr ⟨(mas ..).mpr (mem_filter.mp h).2,
      by unfold V CodexBTodasLasClasesEnCadaLinea.linea;omega⟩
  intro i _ j _ e
  unfold V CodexBTodasLasClasesEnCadaLinea.linea at e
  omega

theorem segunda (d : ℕ) : (derechas d).card≤(unidades false (d+1) 1).card := by
  apply Finset.card_le_card_of_injOn (fun i=>W (2^d-1-i))
  · intro i h
    exact (pertenece ..).mpr ⟨(reflejo ..).mpr (mem_filter.mp h).2.1,by simp only [W];omega⟩
  intro i h j t e
  have a := mem_range.mp (mem_filter.mp h).1
  have b := mem_range.mp (mem_filter.mp t).1
  simp only [W] at e
  omega

end CodexBAvocetasColumnasVisibles
#print axioms CodexBAvocetasColumnasVisibles.alternativas
#print axioms CodexBAvocetasColumnasVisibles.dos
#print axioms CodexBAvocetasColumnasVisibles.separadas
#print axioms CodexBAvocetasColumnasVisibles.primera
#print axioms CodexBAvocetasColumnasVisibles.segunda
