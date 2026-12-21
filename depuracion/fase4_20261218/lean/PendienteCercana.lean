import RelojesCercanos

namespace PrecioVisitante
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Real Finset
noncomputable section

variable {x y l j : ℕ}

/-- Las columnas (600251839738223,378716745326851) y
(683381996816440,431166034846567) tienen determinante uno. -/
theorem enteros {h d : ℤ} (hh : 0 < h)
    (he : 431166034846567*h - 683381996816440*d ≤ 1) :
    378716745326851*h ≤ 600251839738223*d ∧
    (378716745326851*h = 600251839738223*d →
        h = 600251839738223 ∧ d = 378716745326851) ∧
    (h < 600251839738223 → 483615324366283*h < 766512153894657*d) := by
  let r := 431166034846567*h - 683381996816440*d
  let t := 600251839738223*d - 378716745326851*h
  have eh : h = 600251839738223*r + 683381996816440*t := by unfold r t; ring
  have ed : d = 378716745326851*r + 431166034846567*t := by unfold r t; ring
  have hr : r ≤ 1 := he
  have ht : 0 ≤ t := by
    by_contra! hneg
    have hs : t ≤ -1 := Int.le_sub_one_of_lt hneg
    linarith only [eh,hs,hr,hh]
  refine ⟨sub_nonneg.mp ht, ?_, ?_⟩
  · intro ha
    have h0 : t = 0 := sub_eq_zero.mpr ha.symm
    have hp : 0 < r := by linarith only [hh,eh,h0]
    have ee : r = 1 := le_antisymm hr (Int.add_one_le_of_lt hp)
    rw [ee,h0] at eh ed
    constructor <;> linarith only [eh,ed]
  · intro ha
    have hr' : r ≤ -1 := by
      by_contra! hno
      have hn : 0 ≤ r := Int.add_one_le_of_lt hno
      have hu : t < 1 := by linarith only [eh,hn,ha]
      have ht0 : t ≤ 0 := Int.le_of_lt_add_one hu
      have hu' : r < 1 := by linarith only [eh,ht,ha]
      have hr0 : r ≤ 0 := Int.le_of_lt_add_one hu'
      linarith only [hh,eh,ht0,hr0]
    by_cases hq : d < 483615324366283
    · have ident : 431166034846567*(483615324366283*h - 766512153894657*d) =
          483615324366283*r + d := by unfold r; ring
      linarith only [ident,hr',hq]
    · linarith only [ha,hq]

theorem comparacion (hs : SmallDescent 48) (ha : ByTime 2048)
    (hm : Minimo x) (h : l < j) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hp : oddCount y l ≤ 519686666000000) :
    378716745326851*(j-l) ≤ 600251839738223*(oddCount x j - oddCount y l) ∧
    (j-l < 600251839738223 →
      483615324366283*(j-l) < 766512153894657*(oddCount x j - oddCount y l)) := by
  obtain ⟨ho,hf⟩ := piso hs hm
  have a := tope hs ha ho hf he (hm.2 j l y hy he) hp
  obtain ⟨c,_,e⟩ := enteros (by omega) a
  exact ⟨by omega,by intro ha; specialize e (by omega); omega⟩

theorem menor_que_log : 766512153894657 * log 2 < 483615324366283 * log 3 := by
  linarith only [log_intervals.2.1, log_intervals.2.2.1]

end
end PrecioVisitante

#print axioms PrecioVisitante.enteros
#print axioms PrecioVisitante.comparacion
#print axioms PrecioVisitante.menor_que_log
