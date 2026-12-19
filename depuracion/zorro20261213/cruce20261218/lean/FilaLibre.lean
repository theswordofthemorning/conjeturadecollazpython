import ParticionLocal

/-!
  A diferencia de la separación a tiempo igual, la condición persistente
  excluye cualquier combinación de dos fechas tempranas. Se conserva la
  divergencia de Victus 2 en ambas unidades de tiempo.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}
open Filter Topology Auditoria Ritmo
variable {P Q : ℕ → Prop} {ε : ℝ}
open Fuse Fuse.Linear TresPistas CollatzLocal.Narrow.TailDensity
variable {p q : Pt} {k m B : ℕ} {s : Finset Pt}
open Auditoria.Paso

def Barrera (ε : ℝ) (P : ℕ → Prop) (B : ℕ) (s : Finset Pt) (q : ℕ) :=
  let x := 4*q-2
  Clasifica ε P B (lista s) x ∧ Aparte x x (4*q-1) ∧ Tarde ε x x (4*q-1) ∧
    Franja.Lejanas B (rango x) x (0,0) (0,1)

theorem descarte (he : 0<ε) (hf : After m P) (B : ℕ) (s : Finset Pt) :
    Summable (costeQ (fun q => borde P q ∧ ¬Barrera ε P B s q)) := by
  refine suma_subconjunto ?_ (Parejas.traslado
    (paga he hf B (by simp [lista] : ((0,0):Pt) ∈ lista s)
      (by simp [lista] : ((0,1):Pt) ∈ lista s)))
  rintro q ⟨⟨hq,hn⟩,hb⟩
  have hq' : 4*q-2+1=4*q-1 := by omega
  refine ⟨by rwa [levanta,levanta,add_zero,hq'],fun h => hb ?_⟩
  have ha := h.2.2 (0,0) (by simp [lista]) (0,1) (by simp [lista])
  rw [levanta,levanta,add_zero,hq'] at ha
  have hc := ha.resolve_left fun e => hn e.1
  exact ⟨h,hc.2.2.1,hc.2.2.2,hc.2.1⟩

theorem paso (he : 0<ε) (ha : 8<a) (hu : ¬3 ∣ a) (B : ℕ) (s : Finset Pt) :
    ¬ Summable (costeQ (fun q => borde (Pasa a) q ∧ Barrera ε (Pasa a) B s q)) :=
  conservar (peso_infinito ha hu)
    (descarte he (m:=a+1) (fun _ h => paso_T (by omega)) B s)

theorem libres (he : 0<ε) :
    ¬ Summable (costeQ (fun q => q%24=19 ∧ Tarde ε (4*q-2) (4*q-2) (4*q-1))) := by
  intro h
  exact paso he (by decide : 8<10) (by decide) 0 ∅
    (suma_subconjunto (fun _ hu => ⟨hu.1.1,hu.2.2.2.1⟩) h)

theorem piloto (he : 0<ε) (t B : ℕ) (s : Finset Pt) :
    ¬ Summable (costeQ (fun q =>
      borde (Pasa (212383+589824*t)) q ∧ Barrera ε (Pasa (212383+589824*t)) B s q)) := by
  exact paso he (by omega) (by omega) B s

theorem padre (he : 0<ε) (ha : 1<a) (v B : ℕ) (s : Finset Pt) :
    Retira v a ↔ Summable (costeQ (fun q =>
      borde (Marca v a) q ∧ Barrera ε (Marca v a) B s q)) := by
  rw [padre_serie v ha]
  refine ⟨suma_subconjunto (fun _ h => h.1), fun hs => ?_⟩
  by_contra! h
  exact conservar h (descarte he (Franja.estable (marca_estable v a)) B s) hs

theorem total (he : 0<ε) (B : ℕ) (s : Finset Pt) :
    (∀ x : ℕ, 0<x → ∃ i : ℕ, collatz^[i] x=1) ↔
    Summable (costeQ (fun q => Separados q ∧ Barrera ε
      (fun n => SeUnen collatz n (4*q-2)) B s q)) := by
  constructor
  · intro h
    exact suma_subconjunto (fun _ h => h.1) (Fibras.recortar (Fibras.total.mp h))
  intro h
  apply Fibras.total.mpr
  refine suma_subconjunto ?_ (Fibras.serie_union h (Parejas.traslado (omite he 0 B (lista s))))
  rintro q ⟨hs,_⟩
  by_cases hv : Ventana ε 0 B (lista s) (4*q-2)
  · left
    refine ⟨hs,?_⟩
    let P := fun n => SeUnen collatz n (4*q-2)
    have hf : After 0 P := Franja.estable (fun _ _ e h => e.simetria.transita h)
    have he : ¬(P (lift (0,0) (4*q-2)) ↔ P (lift (0,1) (4*q-2))) := by
      intro hx
      have hy : P (lift (0,0) (4*q-2)) := by rw [levanta,add_zero]; exact .reflexiva _ _
      have hz := hx.mp hy
      rw [levanta,show 4*q-2+1=4*q-1 by have := hs.1; omega] at hz
      exact hs.2 (SeUnen.simetria hz)
    have hc := hv.clasifica hf (by simp [lista]) (by simp [lista]) he
    have hu := (hc.2.2 (0,0) (by simp [lista]) (0,1) (by simp [lista])).resolve_left
      fun e => he e.1
    have hh := hu.2.2
    rw [levanta,levanta,add_zero,show 4*q-2+1=4*q-1 by have := hs.1; omega] at hh
    exact ⟨hc,hh.1,hh.2,hu.2.1⟩
  exact .inr hv

#print axioms descarte
#print axioms paso
#print axioms libres
#print axioms piloto
#print axioms padre
#print axioms total
end RelojesLibres
