import Apartadas

/-!
  Dos colores efectivos en una lista finita. La partición observada a
  fecha ℓ ya es exacta para todas las citas libres en la ventana alta.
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

theorem Ventana.vista (h : Ventana ε m B s u) :
    dos s (rango u) u ∧ ∀ p ∈ s, ∀ q ∈ s,
      juntas (rango u) u p q ∨ Franja.Lejanas B (rango u) u p q := by
  have h1 := h.aspecto
  unfold Franja.Aspecto plazo at h1
  simp only [Nat.div_one] at h1
  exact ⟨h1.1,h1.2.2⟩

theorem Ventana.juntas_color (h : Ventana ε m B s u) (hf : After m P)
    (hp : p ∈ s) (hq : q ∈ s) (he : juntas (rango u) u p q) :
    P (lift p u) ↔ P (lift q u) := by
  rw [←color hf (h.perfiles p hp) h.base h.cabe,
      ←color hf (h.perfiles q hq) h.base h.cabe,recorrido,recorrido,(exacta.mp he).1]

theorem Ventana.distingue (h : Ventana ε m B s u) (hf : After m P) (hp : p ∈ s)
    (hq : q ∈ s) (hne : ¬(P (lift p u) ↔ P (lift q u))) {r w : Pt}
    (hr : r ∈ s) (hw : w ∈ s) :
    (P (lift r u) ↔ P (lift w u)) ↔ juntas (rango u) u r w := by
  have hu := dos_cubren h.vista.1 hp hq (fun e => hne (h.juntas_color hf hp hq e))
  refine ⟨fun he => ?_,h.juntas_color hf hr hw⟩
  rcases hu _ hr with e|e <;> rcases hu _ hw with f|f
  · exact Eq.trans e (Eq.symm f)
  · exact (hne (((h.juntas_color hf hr hp e).symm.trans he).trans
      (h.juntas_color hf hw hq f))).elim
  · exact (hne (((h.juntas_color hf hw hp f).symm.trans he.symm).trans
      (h.juntas_color hf hr hq e))).elim
  · exact Eq.trans e (Eq.symm f)

def Clasifica (ε : ℝ) (P : ℕ → Prop) (B : ℕ) (s : Finset Pt) (u : ℕ) :=
  dos s (rango u) u ∧ Vigentes s u ∧
  ∀ p ∈ s, ∀ q ∈ s, (P (lift p u) ↔ P (lift q u)) ∧ Familia (rango u) u p q ∨
    ¬(P (lift p u) ↔ P (lift q u)) ∧ Franja.Lejanas B (rango u) u p q ∧
      Aparte u (lift p u) (lift q u) ∧ Tarde ε u (lift p u) (lift q u)

theorem Ventana.clasifica (h : Ventana ε m B s u) (hf : After m P)
    (hp : p ∈ s) (hq : q ∈ s) (hne : ¬(P (lift p u) ↔ P (lift q u))) :
    Clasifica ε P B s u := by
  refine ⟨h.vista.1,fun r hr w hw _ hk =>
    equivalencia (h.perfiles _ hr) (h.perfiles _ hw) hk,?_⟩
  intro r hr w hw
  have he := h.distingue hf hp hq hne hr hw
  by_cases eq : juntas (rango u) u r w
  · exact .inl ⟨he.mpr eq,certifica eq⟩
  have hn := he.not.mpr eq
  have ha := apartadas hf h.base (h.perfiles _ hr) (h.perfiles _ hw) hn
  exact .inr ⟨hn,(h.vista.2 r hr w hw).resolve_left eq,ha,ha.tarde h.fechas⟩

theorem paga (he : 0<ε) (hf : After m P) (B : ℕ) (hp : p ∈ s) (hq : q ∈ s) :
    Summable (costeQ (fun u => ¬(P (lift p u) ↔ P (lift q u)) ∧
      ¬ Clasifica ε P B s u)) := by
  refine suma_subconjunto ?_ (omite he m B s)
  rintro u ⟨h,hn⟩ hu
  exact hn (hu.clasifica hf hp hq h)

theorem conservar (h : ¬ Summable (costeQ P))
    (he : Summable (costeQ (fun x => P x ∧ ¬ Q x))) :
    ¬ Summable (costeQ (fun x => P x ∧ Q x)) := by
  intro hs
  apply h
  refine suma_subconjunto ?_ (Fibras.serie_union hs he)
  intro x hx
  by_cases e : Q x
  · exact .inl ⟨hx,e⟩
  exact .inr ⟨hx,e⟩

#print axioms Ventana.vista
#print axioms Ventana.juntas_color
#print axioms Ventana.distingue
#print axioms Ventana.clasifica
#print axioms paga
#print axioms conservar
end RelojesLibres
