import AltaLista

/-!
  La dicotomía de familias vale simultáneamente para todas las pruebas
  que se conservan por T encima de la cota. Si una de ellas cambia, ya
  determina por completo la partición observable y la de cada otra
  prueba que cambie en la lista.
-/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}
open Filter Topology Fuse Fuse.Linear TresPistas
variable {ε : ℝ} {f : ℕ → ℕ} {p q : Pt}
variable {D : ℝ} {s t m : ℕ} {P : ℕ → Prop}
open CollatzLocal.Narrow.TailDensity
variable {r w : Pt} {Q : ℕ → Prop}

def actividad (P : ℕ → Prop) (u : ℕ) := ∃ p ∈ lista u, ∃ q ∈ lista u,
  ¬(P (lift p u) ↔ P (lift q u))

def Particion (P : ℕ → Prop) (u : ℕ) := ∀ p ∈ lista u, ∀ q ∈ lista u,
  (P (lift p u) ↔ P (lift q u)) ↔ Familia (rango u) u p q

def Aparta (u : ℕ) (p q : Pt) :=
  Franja.Lejanas (borde u) (rango u) u p q ∧
  (∀ i j, Temprano (margenLista u) u i → Temprano (margenLista u) u j →
    advance (lift p u) i ≠ advance (lift q u) j) ∧
  (∀ s t, TempranoC (margenLista u) u s → TempranoC (margenLista u) u t →
    collatz^[s] (lift p u) ≠ collatz^[t] (lift q u))

theorem Regular.iguales (h : Regular u) (hf : After m P) (hm : m ≤ cota u)
    (hp : p ∈ lista u) (hq : q ∈ lista u) (he : juntas (rango u) u p q) :
    P (lift p u) ↔ P (lift q u) := by
  have hi := RelojesLibres.hasta h.inicio (Nat.le_succ _)
  rw [←h.color hf hm hp hi,←h.color hf hm hq hi,recorrido,recorrido,(exacta.mp he).1]

theorem Regular.particion (h : Regular u) (hf : After m P) (hm : m ≤ cota u)
    (ha : actividad P u) : Particion P u := by
  obtain ⟨p,hp,q,hq,he⟩ := ha
  have hu := dos_cubren h.dos hp hq (fun e => he (h.iguales hf hm hp hq e))
  intro r hr w hw
  rw [familia_iff]
  refine ⟨fun ht => ?_,h.iguales hf hm hr hw⟩
  rcases hu _ hr with e|e <;> rcases hu _ hw with f|f
  · exact Eq.trans e (Eq.symm f)
  · exact (he (((h.iguales hf hm hr hp e).symm.trans ht).trans
      (h.iguales hf hm hw hq f))).elim
  · exact (he (((h.iguales hf hm hw hp f).symm.trans ht.symm).trans
      (h.iguales hf hm hr hq e))).elim
  · exact Eq.trans e (Eq.symm f)

theorem Regular.aparta (h : Regular u) (hf : After m P) (hm : m ≤ cota u)
    (hp : p ∈ lista u) (hq : q ∈ lista u)
    (he : ¬(P (lift p u) ↔ P (lift q u))) : Aparta u p q := by
  have ht : ∀ i j, Temprano (margenLista u) u i → Temprano (margenLista u) u j →
      advance (lift p u) i ≠ advance (lift q u) j := by
    intro i j hi hj e
    exact he ((h.color hf hm hp hi).symm.trans (e.symm ▸ h.color hf hm hq hj))
  refine ⟨(h.salta p hp q hq).resolve_left (fun e => he (h.iguales hf hm hp hq e)),ht,?_⟩
  intro s t hs ht' e
  obtain ⟨i,j,hi,hj,heq,_⟩ := simultaneas (h.puede hp) (h.puede hq) hs ht' e
  exact ht _ _ hi hj heq

theorem Regular.todo (h : Regular u) (hf : After m P) (hm : m ≤ cota u)
    (ha : actividad P u) (hp : p ∈ lista u) (hq : q ∈ lista u)
    (hl : rango u≤k) (hk : Temprano (margenLista u) u (k+1)) :
    ((P (lift p u) ↔ P (lift q u)) ↔ Familia k u p q) ∧ Acuerdo k u p q := by
  have hu := h.doble hp hq hk
  refine ⟨⟨fun he => certifica (persiste (familia_iff.mp
    ((h.particion hf hm ha p hp q hq).mp he)) hl),fun he => ?_⟩,hu⟩
  by_contra hn
  obtain ⟨i,hi,j,hj,e⟩ := hu.1.mpr he
  have hk' := RelojesLibres.hasta hk (Nat.le_succ _)
  exact (h.aparta hf hm hp hq hn).2.1 _ _ (RelojesLibres.hasta hk' hi)
    (RelojesLibres.hasta hk' hj) e

theorem Regular.coinciden (h : Regular u) (hf : After m P) (hg : After m Q)
    (hm : m ≤ cota u) (ha : actividad P u) (hb : actividad Q u)
    (hp : p ∈ lista u) (hq : q ∈ lista u) :
    (P (lift p u) ↔ P (lift q u)) ↔ (Q (lift p u) ↔ Q (lift q u)) :=
  (h.particion hf hm ha p hp q hq).trans (h.particion hg hm hb p hp q hq).symm

end
#print axioms Regular.iguales
#print axioms Regular.particion
#print axioms Regular.aparta
#print axioms Regular.todo
#print axioms Regular.coinciden
end Escalas
