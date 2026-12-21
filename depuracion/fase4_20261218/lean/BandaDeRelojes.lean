import EncuentroAbierto

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

theorem proyeccion {h d : ℤ} (ha : 4300088629776831*h - 6815479227973696*d ≤ 25) :
    (-83130157078217 < h → h < 600251839738223 →
      4300088629776831*h ≤ 6815479227973696*d) ∧
    (0 < h → 378716745326851*h ≤ 600251839738223*d) := by
  let v := 4300088629776831*h - 6815479227973696*d
  let u := 483615324366283*h - 766512153894657*d
  have eh : h = 6815479227973696*u - 766512153894657*v := by unfold u v; ring
  have ed : d = 4300088629776831*u - 483615324366283*v := by unfold u v; ring
  have he : v ≤ 25 := ha
  have caso (ht : -83130157078217 < h) (hv : 0 < v) :
      600251839738223 ≤ h ∧ 2*v ≤ 17*u := by
    have hv1 : 1 ≤ v := Int.add_one_le_of_lt hv
    have hu : 0 < u := by linarith only [ht,eh,hv1]
    have hu1 : 1 ≤ u := Int.add_one_le_of_lt hu
    by_cases e : u = 1
    · have h8 : v ≤ 8 := by
        by_contra! hno
        have h9 : 9 ≤ v := Int.add_one_le_of_lt hno
        linarith only [ht,eh,e,h9]
      constructor <;> linarith only [e,h8,eh]
    have hu2 : 2 ≤ u := Int.add_one_le_of_lt (lt_of_le_of_ne hu1 (Ne.symm e))
    by_cases e' : u = 2
    · have h17 : v ≤ 17 := by
        by_contra! hno
        have h18 : 18 ≤ v := Int.add_one_le_of_lt hno
        linarith only [ht,eh,e',h18]
      constructor <;> linarith only [e',h17,eh]
    have hu3 : 3 ≤ u := Int.add_one_le_of_lt (lt_of_le_of_ne hu2 (Ne.symm e'))
    constructor <;> linarith only [eh,hu3,he]
  constructor
  · intro h1 h2
    by_contra! e
    exact h2.not_ge (caso h1 (sub_pos.mpr e)).1
  · intro hp
    by_cases hv : 0 < v
    · have z := (caso (lt_trans (by decide) hp) hv).2
      linarith only [z,eh,ed]
    · have hv0 : 4300088629776831*h - 6815479227973696*d ≤ 0 := le_of_not_gt hv
      linarith only [hv0,hp]

theorem veinticinco (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hw : oddCount y l ≤ 10470000000000000) :
    (4300088629776831:ℤ) * ((j:ℤ)-l) -
        6815479227973696 * ((oddCount x j:ℤ)-oddCount y l) ≤ 25 := by
  have hw' : (oddCount y l:ℤ) ≤ 10470000000000000 := by exact_mod_cast hw
  by_contra! ht
  have hu := Int.add_one_le_of_lt ht
  linarith only [hu,hw',lineal hs ha hm hy he]

end
end CotaAbierta

#print axioms CotaAbierta.proyeccion
#print axioms CotaAbierta.veinticinco
