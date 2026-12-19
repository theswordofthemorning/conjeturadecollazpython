import CitaBinaria
import MargenMovil

/-!
  Los dos caminos clásicos hasta el final de sus primeros k pasos de T
  pueden reunirse en cualquier fecha, incluso en una operación impar sin
  completar. Basta un bit de margen para certificar la equivalencia.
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

def Cabe (D : ℝ) (u : ℕ) (p : Pt) :=
  Reserva D (3^p.1) p.2 u (lift p u)

def LibreC (k u : ℕ) (p q : Pt) :=
  ∃ s ≤ clock (lift p u) k, ∃ t ≤ clock (lift q u) k,
    collatz^[s] (lift p u) = collatz^[t] (lift q u)

def Acuerdo (k u : ℕ) (p q : Pt) :=
  (Libre k u p q ↔ Familia k u p q) ∧ (LibreC k u p q ↔ Familia k u p q)

theorem cita (hp : Cabe D u p) (hq : Cabe D u q) (hi : Temprano D u i)
    (hj : Temprano D u j) (he : advance (lift p u) i = advance (lift q u) j) :
    i=j ∧ juntas i u p q := by
  obtain ⟨h1,h2⟩ := juntos hp hq hi hj he
  subst j
  rw [impares,impares] at h2
  rw [recorrido,recorrido] at he
  exact ⟨rfl,exacta.mpr ⟨he,h2⟩⟩

theorem de_T (hp : Cabe D u p) (hq : Cabe D u q) (hk : Temprano D u k) :
    Libre k u p q ↔ Familia k u p q := by
  constructor
  · rintro ⟨i,hi,j,hj,he⟩
    exact certifica (persiste (cita hp hq (hasta hk hi) (hasta hk hj) he).2 hi)
  intro h
  refine ⟨k,le_rfl,k,le_rfl,?_⟩
  rw [recorrido,recorrido]
  exact (exacta.mp (familia_iff.mp h)).1

theorem de_C (hp : Cabe D u p) (hq : Cabe D u q) (hk : Temprano D u (k+1)) :
    LibreC k u p q ↔ Familia k u p q := by
  constructor
  · rintro ⟨s,hs,t,ht,he⟩
    obtain ⟨i,j,hi,hj,heq⟩ := alineacion he
    obtain ⟨hi',h1⟩ := paso_mas hi (by unfold extra; split <;> omega) hs
    obtain ⟨hj',h2⟩ := paso_mas hj (by unfold extra; split <;> omega) ht
    obtain ⟨hu,hv⟩ := cita hp hq (hasta hk hi') (hasta hk hj') heq
    rcases le_or_gt i k with h|h
    · exact certifica (persiste hv h)
    rw [h1 h,h2 (by omega),ordinary,ordinary] at he
    have hl := hasta hk (Nat.le_succ k)
    exact certifica (cita hp hq hl hl he).2
  intro h
  refine ⟨_,le_rfl,_,le_rfl,?_⟩
  rw [ordinary,ordinary,recorrido,recorrido]
  exact (exacta.mp (familia_iff.mp h)).1

theorem acuerdo (hp : Cabe D u p) (hq : Cabe D u q) (hk : Temprano D u (k+1)) :
    Acuerdo k u p q :=
  ⟨de_T hp hq (hasta hk (Nat.le_succ k)),de_C hp hq hk⟩

theorem abarca (hu : cumple u) (hv : 0<u) (hp : p ∈ Listas.formas (rango u)) :
    Cabe (margenLista u) u p := by
  unfold Cabe
  rw [lift,Nat.add_comm]
  exact reserva hu (admite_lista hv) (lista_coef hp)

end
#print axioms cita
#print axioms de_T
#print axioms de_C
#print axioms acuerdo
#print axioms abarca
end Escalas
