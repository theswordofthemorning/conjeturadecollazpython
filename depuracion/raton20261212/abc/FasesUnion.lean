/- Las quince fases originales, con el reloj y las definiciones
   de PrecioFantasma y CuentaCamaleonas. -/
import BaseLista
import CadenaUnion
namespace Camaleonas.Uniones
open Salidas CambiosFantasma Real OAI.NumberTheory.ABC
open PuenteFases (F referencia)

theorem fases_cerradas : ∀ a ∈ fases, a≤136 ∧ F a ∈ fases := by decide +kernel

theorem terminal {a : ℕ} (ha : a ∈ fases) (n : ℕ) : referencia n a≤136 := by
  induction n generalizing a with
  | zero => exact (fases_cerradas a ha).1
  | succ n ih => exact ih (fases_cerradas a ha).2

theorem convertir {x : ℕ} {cs : List CambiosFantasma.Tramo}
    (hv : Valida cs) (hi : Imitacion x cs) : Cadena 136 x (pasos cs) cs.length := by
  induction cs generalizing x with
  | nil => exact .vacia x
  | cons c cs ih =>
    have hh := (hv c (by simp)).2
    have ht : Valida cs := fun a h => hv a (by simp [h])
    exact .unir (a:=c.g) ⟨hi.1,(fases_cerradas _ hh).1,terminal hh c.l⟩ (ih ht hi.2)

theorem quince (hABC : Conjecture) {δ : ℝ} (he : 0<δ) (hu : δ<1) :
    ∃ A : ℝ, 0≤A ∧ ∀ x : ℕ, ∀ cs : List CambiosFantasma.Tramo,
      0<x → Valida cs → Imitacion x cs →
      velocidad*pasos cs≤(razon δ^((cs.length+1)/2)-1)*(A+log ((x:ℝ)+1)) := by
  obtain ⟨A,hA,hh⟩ := cadena hABC he hu 136
  exact ⟨A,hA,fun x cs hx hv hi => hh x _ _ hx (convertir hv hi)⟩

#print axioms fases_cerradas
#print axioms convertir
#print axioms quince
end Camaleonas.Uniones
