import PilotoFases

/-!
  Dos imitaciones exactas que ya impone el padre del piloto. Se
  verifican los dos bordes, incluida la primera paridad que falla.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

theorem derecha (t : ℕ) :
    iterar 3 (sitio 212383 t)+5 = 2^12*(175+486*t) := by
  rw [show sitio 212383 t=212383+2^3*(73728*t) by unfold sitio;ring,
    (Reinicios.alzar ..).1,show iterar 3 212383=716795 by decide +kernel,
    show Reinicios.peso 3 212383=3 by decide +kernel]
  ring

theorem izquierda (t : ℕ) :
    iterar 7 (sitio 212382 t)+1 = 2^8*(525+1458*t) := by
  rw [show sitio 212382 t=212382+2^7*(4608*t) by unfold sitio;ring,
    (Reinicios.alzar ..).1,show iterar 7 212382=134399 by decide +kernel,
    show Reinicios.peso 7 212382=4 by decide +kernel]
  ring

theorem fijas (t : ℕ) :
    let u := iterar 3 (sitio 212383 t)
    let v := iterar 7 (sitio 212382 t)
    Sigue 12 u 5 ∧ ¬ Sigue 13 u 5 ∧ Sigue 8 v 1 ∧ ¬ Sigue 9 v 1 := by
  dsimp only
  rw [sigue,sigue,sigue,sigue,derecha,izquierda]
  omega

theorem sin_otras (t : ℕ) :
    ¬ copia 13 (iterar 3 (sitio 212383 t)) ∧ ¬ copia 9 (iterar 7 (sitio 212382 t)) := by
  have hh := derecha t
  have hu := izquierda t
  constructor <;> rintro ⟨g,hg,h⟩ <;> simp [fases] at hg <;> omega

#print axioms derecha
#print axioms izquierda
#print axioms fijas
#print axioms sin_otras
end
end Baile
