import Saltos
import Receptores
import Arranque846
import Level.Family.All

/-!
  Resultado de las sustituciones de Ratón y Leonas en el argumento
  de cuenta de Banthia. Los datos de perfiles y las leyes requeridas
  se proporcionan en CuentaCompleta.lean.
-/
namespace Ratón.Flexible
open CollatzLocal CollatzLocal.Narrow CollatzLocal.Narrow.LiftReplay CollatzLocal.Five
open Filter Finset

theorem recuento {G F : Finset ℕ} {s : Chart}
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739)
    (hl : LiftLoss G F 600 1800 512) (e : s.seed = 90)
    (audit : Audited s 6 182 2610 26083328) (hc : Laws s G 600) (hf : Laws s F 2400)
    (htree : NewTree.PrincipalTable) (ofertas : ∀ y ∈ F, Offers y) :
    ∀ N ≥ 512, N ≤ 2 ^ 405924 * (clockBand N).card := by
  have h := Reloj.salida398 hg hG hl e audit hc hf
  exact fun _ hn => banda htree (salida h) ofertas hn

theorem suelo (h : ∀ N ≥ 512, N ≤ 2 ^ 405924 * (clockBand N).card) (N : ℕ) :
    ⌊(1 / 2 ^ (405924 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  Gate.floor_general (by decide) (h N)

theorem al_uno (h : ∀ N ≥ 512, N ≤ 2 ^ 405924 * (clockBand N).card) :
    3 ≤ (2:ℝ)^405924 * Raices.atomo 1 :=
  Raices.Banda.cota ((eventually_ge_atTop (512:ℕ)).mono h)

theorem digitos : 10 ^ 122195 < (2 : ℕ) ^ 405924 ∧
    (2 : ℕ) ^ 405924 < 10 ^ 122196 ∧ 414806 = 405924 + 8882 := by decide +kernel

#print axioms recuento
#print axioms suelo
#print axioms al_uno
#print axioms digitos
end Ratón.Flexible
