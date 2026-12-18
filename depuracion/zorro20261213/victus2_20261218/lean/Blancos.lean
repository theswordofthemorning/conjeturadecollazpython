import Masas
/-!
Si 3 divide m se cambia el objetivo de primera entrada a T(m).
Para el test de reunión el componente sigue siendo el de m.
-/
namespace Auditoria
open Finset Filter Topology CollatzLocal CollatzPosDens.Level.FixedTime
open scoped Classical

def blanco (m : ℕ) := if m % 3 = 0 then tmap m else m
def aterriza (b n : ℕ) := ∃ t : ℕ, collatz^[t] n = b ∧ ∀ j < t, b < collatz^[j] n

theorem valida {m : ℕ} (hm : m%2=1) :
    0 < blanco m ∧ ¬ 3 ∣ blanco m ∧ SeUnen collatz m (blanco m) := by
  unfold blanco
  split
  · refine ⟨?_,?_,un_paso m⟩ <;> unfold tmap <;> split <;> omega
  · exact ⟨by omega,by omega,.reflexiva _ _⟩

/-- Orden de los cuantificadores: primero m, después p y por fin la progresión. -/
theorem receptor {m : ℕ} (hm : m%2=1) :
    ∃ p : ℝ, Ceiling.CommonDensity (aterriza (blanco m)) p ∧ 0 < p ∧
      (∀ y, aterriza (blanco m) y → SeUnen collatz y m) ∧
      1 ≤ ((2^(3746232315 : ℕ) * (22 * blanco m) : ℕ) : ℝ)*p := by
  obtain ⟨hb,hu,he⟩ := valida hm
  obtain ⟨p,h,hp,hc⟩ := Descent.first_landing (blanco m) (blanco m) le_rfl
  have k : blanco m < 2*blanco m := by omega
  refine ⟨p,?_,hp.mpr ⟨k,hu⟩,?_,hc k hu⟩
  · intro u r hpos
    refine (h u r hpos).congr' (Eventually.of_forall fun N => ?_)
    congr 3
  · rintro y ⟨t,ht,_⟩
    have e : SeUnen collatz y (blanco m) := ⟨t,0,ht⟩
    exact e.transita he.simetria

theorem receptor_directo {m : ℕ} (hm : 0 < m) :
    ∃ p : ℝ, Ceiling.CommonDensity (aterriza m) p ∧ (0 < p ↔ ¬ 3 ∣ m) := by
  obtain ⟨p,h,hp,_⟩ := Descent.first_landing m m le_rfl
  refine ⟨p,?_,hp.trans (and_iff_right (by omega))⟩
  intro u r hpos
  refine (h u r hpos).congr' (Eventually.of_forall fun N => ?_)
  congr 3

theorem formula_padre {r : ℕ} (hr : r%2=1) (t : ℕ) :
    blanco (589824*t+r) =
    if r%3=0 then 884736*t+(3*r+1)/2 else 589824*t+r := by
  unfold blanco tmap
  split_ifs <;> omega

theorem blanco_212383 (t : ℕ) : blanco (589824*t+212383) = 589824*t+212383 := by
  rw [formula_padre (by decide)]
  rfl

theorem es_menor_si {m : ℕ} (x : ℕ) (hx : 0 < x) (hm : m%2=1)
    (h : SeUnen tmap x (blanco m)) (hx' : x < m) : Menor m := by
  exact ⟨x,hx,hx',(valida hm).2.2.transita (mismos_relojes.mp h).simetria⟩

theorem receptor_posterior {m z : ℕ} (h : SeUnen tmap m z) (hz : 0 < z) (hu : ¬3 ∣ z) :
    ∃ p : ℝ, Ceiling.CommonDensity (aterriza z) p ∧ 0 < p ∧
      (∀ y, aterriza z y → SeUnen collatz y m) ∧
      1 ≤ ((2^(3746232315 : ℕ) * (22 * z) : ℕ) : ℝ)*p := by
  obtain ⟨p,hp,he,hc⟩ := Descent.first_landing z z le_rfl
  have k : z < 2*z := by omega
  refine ⟨p,?_,he.mpr ⟨k,hu⟩,?_,hc k hu⟩
  · intro u r hu'
    exact hp u r hu'
  · rintro y ⟨t,ht,_⟩
    have e : SeUnen collatz y z := ⟨t,0,ht⟩
    exact e.transita (mismos_relojes.mp h).simetria

#print axioms receptor_posterior
#print axioms receptor
#print axioms receptor_directo
#print axioms formula_padre
#print axioms blanco_212383
#print axioms es_menor_si
end Auditoria
