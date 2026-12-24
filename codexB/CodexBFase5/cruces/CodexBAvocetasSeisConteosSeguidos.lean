import CodexBAvocetasLaCuartaSeRepite

/- Codex B · R796 · Avocetas. Seis conteos exactos seguidos descartan toda excepción anterior desde la profundidad dos. La clasificación completa equivale a que ese control pase arbitrariamente arriba. -/
namespace CodexBAvocetasSeisConteosSeguidos
open Finset
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta siempre)
open CodexBAvocetasOSiempreExcepciones (SoloTres arbitrarias)
open CodexBAvocetasTresFirmasEnUnaFecha (tres equiv rango_tres)
open CodexBAvocetasCincuentaYCuatro (prediccion)
open CodexBAvocetasLaCuartaSeRepite (repite)
open CodexBAvocetasCertificado (toca lectura)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

local instance (d i : ℕ) : Decidable (Empareja d i) := by
  unfold Empareja CodexBAvocetasUnSoloEmparejamientoLocal.Dos CodexBAvocetasUnSoloEmparejamientoLocal.Par
  simp only [←lectura]
  infer_instance

def halladas (j : ℕ) := (range (2^(j+2))).filter (Empareja (j+2))
def Pasa (b : ℕ) := ∀ k<6, (halladas (b+k)).card=prediccion (b+k)

variable {b j i : ℕ}

theorem incluye (j : ℕ) : tres j ⊆ halladas j := by
  intro i h
  have a := rango_tres h
  exact mem_filter.mpr ⟨mem_range.mpr a,siempre a ((equiv ..).mp h)⟩

theorem detecta (h : Cuarta (j+2) i) : prediccion j<(halladas j).card := by
  apply card_lt_card
  refine ⟨incluye j,fun t=>?_⟩
  have e : i∈halladas j := mem_filter.mpr ⟨mem_range.mpr h.1,h.2.1⟩
  exact h.2.2 ((equiv ..).mp (t e))

theorem anteriores (t : Pasa b) (l : j≤b) (i : ℕ) : ¬Cuarta (j+2) i := by
  intro h
  let m := (b-j+5)/6
  obtain ⟨a,f⟩ := repite h m
  have e := detecta f
  have r : b+(j+6*m-b)=j+6*m := by unfold m;omega
  have u := t (j+6*m-b) (by unfold m;omega)
  rw [r] at u
  exact e.ne u.symm

theorem equivalencia : SoloTres ↔ ∀ H, ∃ b≥H, Pasa b := by
  constructor
  · intro u H
    refine ⟨H,le_rfl,fun k _=>?_⟩
    have z : halladas (H+k)=tres (H+k) := by
      apply Subset.antisymm _ (incluye _)
      intro i h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact (equiv ..).mpr ((u _ _ (mem_range.mp a)).mp b)
    rw [z,prediccion]
  intro t
  by_contra! v
  obtain ⟨d,l,i,_,h⟩ := arbitrarias.mp v 2
  obtain ⟨b,e,z⟩ := t d
  have f := anteriores z (show d-2≤b by omega) i
  rw [Nat.sub_add_cancel l] at f
  exact f h

end CodexBAvocetasSeisConteosSeguidos
#print axioms CodexBAvocetasSeisConteosSeguidos.incluye
#print axioms CodexBAvocetasSeisConteosSeguidos.detecta
#print axioms CodexBAvocetasSeisConteosSeguidos.anteriores
#print axioms CodexBAvocetasSeisConteosSeguidos.equivalencia
