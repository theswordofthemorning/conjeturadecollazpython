import PendienteAbierta

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

/-- La base (317,200), (-84,-53) abarca toda la franja de interés. -/
theorem hueco {h d : ℤ} (hh : -401 < h) (hk : h < 401)
    (hv : 0 < 4300088629776831*h - 6815479227973696*d) :
    12954181352084 ≤ 4300088629776831*h - 6815479227973696*d ∧
    (0 ≤ h → 32250044516227 ≤ 4300088629776831*h - 6815479227973696*d) := by
  let a := 53*h - 84*d
  let b := 200*h - 317*d
  have eh : h = 317*a - 84*b := by unfold a b; ring
  have ev : 4300088629776831*h - 6815479227973696*d =
      32250044516227*a + 12954181352084*b := by unfold a b; ring
  have ha : 0 ≤ a := by
    by_contra! hn
    have hu : a ≤ -1 := Int.le_sub_one_of_lt hn
    have hu' : b < 1 := by linarith only [eh,hh,hu]
    have hw : b ≤ 0 := Int.le_of_lt_add_one hu'
    linarith only [hv,ev,hu,hw]
  have hb : 0 ≤ b := by
    by_contra! hn
    have hu : b ≤ -1 := Int.le_sub_one_of_lt hn
    have hu' : a < 1 := by linarith only [eh,hk,hu]
    have hw : a ≤ 0 := Int.le_of_lt_add_one hu'
    linarith only [hv,ev,hu,hw]
  have hp : 1 ≤ a+b := Int.add_one_le_of_lt (show 0 < a+b by linarith only [hv,ev,ha,hb])
  constructor
  · linarith only [hp,ha,ev]
  · intro hi
    have hu : 1 ≤ a := Int.add_one_le_of_lt (show 0 < a by linarith only [hp,eh,hi])
    linarith only [hb,hu,ev]

theorem cuatrocientas (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x)
    (hw : oddCount y l ≤ 20000000000000000000000000000 ∨
      (l ≤ j ∧ oddCount y l ≤ 50000000000000000000000000000))
    (hp : j ≤ l+400) (hn : l ≤ j+400) :
    (4300088629776831:ℤ)*((j:ℤ)-l) ≤ 6815479227973696*((oddCount x j:ℤ)-oddCount y l) := by
  by_contra! e
  have a := hueco (by omega) (by omega) (sub_pos.mpr e)
  have g := lineal hs ha hm hy he
  rcases hw with z|⟨t,z⟩
  · have hz : (oddCount y l:ℤ) ≤ 20000000000000000000000000000 := by exact_mod_cast z
    linarith only [a.1,hz,g]
  · have hz : (oddCount y l:ℤ) ≤ 50000000000000000000000000000 := by exact_mod_cast z
    have u := a.2 (by omega)
    linarith only [u,hz,g]

end
end CotaAbierta

#print axioms CotaAbierta.hueco
#print axioms CotaAbierta.cuatrocientas
