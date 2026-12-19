import SalidaReal

/-!
  Los dos lectores comparten ley en el límite, en variación total.
  La consulta y la fecha del segundo programa pueden elegirse
  después de ver la muestra, respetando el mínimo de la fecha.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}
open Filter Topology Longitud CollatzLocal.Power
open scoped Classical
noncomputable section
variable {p ε : ℝ}
variable {F : ℕ → Bool → Prop} {v : ℕ → Bool}
def modo (m : ℕ) : Bool := decide (Futuro.repite m)
def clasifica_bien (v : ℕ → Bool) := ∀ y, buena y → (v y ↔ Futuro.repite (etiqueta y))
def consulta (F : ℕ → Bool → Prop) (v : ℕ → Bool) (y : ℕ) := F (etiqueta y) (v y)
def peso (F : ℕ → Bool → Prop) := ley (fun m => F m (modo m))

theorem directo : clasifica_bien repitio := fun _ h => suficiente h
theorem destino {f : ℕ → ℕ} (h : ∀ y, salida y≤f y) :
    clasifica_bien (fun y => ciclo y (f y)) := fun y hy => clasifica hy (h y)

theorem cierta (h : clasifica_bien v) (hy : buena y) : v y=modo (etiqueta y) := by
  rw [modo,Bool.eq_iff_iff,decide_eq_true_iff]
  exact h y hy

theorem frecuencia (F : ℕ → Bool → Prop) (h : clasifica_bien v) :
    Todas (consulta F v) (peso F) :=
  Longitud.acerca lector (Longitud.pesos basta crece_doble crece_doble (fun m => F m (modo m)))
    (fun _ hy => by rw [consulta,cierta h hy];rfl)

theorem conjunta (he : 0<ε) :
    ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      ∀ (v : ℕ → Bool), clasifica_bien v → ∀ F : ℕ → Bool → Prop,
        |mide (consulta F v) N M b - peso F| < ε := by
  have hg : ∀ᶠ s in muestras,
      ∀ F : ℕ → Prop, |mide (fun y => F (etiqueta y)) s.N s.M s.b - ley F| < ε/2 :=
    Longitud.total basta crece_doble crece_doble (half_pos he)
  have hz : Tendsto (tasa (fun y => ¬buena y)) muestras (𝓝 0) := by
    have h := (uniforme.mp lector).const_sub 1
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [longitud] with s hs
    exact (Seleccion.complemento (fun i => buena (s.valor i)) hs).symm
  apply concreta (P:=fun s => ∀ v, clasifica_bien v → ∀ F,
    |mide (consulta F v) s.N s.M s.b - peso F| < ε)
  filter_upwards [hg,hz.eventually_lt_const (half_pos he)] with s ha hb
  intro v hv F
  let G := fun m => F m (modo m)
  have ht : ∀ y, buena y → (consulta F v y ↔ G (etiqueta y)) :=
    fun y hy => by rw [consulta,cierta hv hy]
  have hv' : |mide (consulta F v) s.N s.M s.b - mide (fun y => G (etiqueta y)) s.N s.M s.b| <
      ε/2 := (cerca ht s.M s.b s.N).trans_lt hb
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hv' (ha G)).trans_eq (add_halves ε))

#print axioms directo
#print axioms destino
#print axioms frecuencia
#print axioms conjunta
end
end Desfase
