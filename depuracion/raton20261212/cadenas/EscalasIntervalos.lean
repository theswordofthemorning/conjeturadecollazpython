/- El ancho L y los dos orígenes pueden variar con el horizonte. -/
import AcumularIntervalos
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset
variable {a n b x y K L r : ℕ}

theorem dividir_ancho (hL : 0<L) (hn : n≤K*(r*L)) : n/L≤K*r := by
  apply Nat.le_of_mul_le_mul_right _ hL
  rw [mul_assoc]
  exact (Nat.div_mul_le_self n L).trans hn

theorem escalas (hs : Concentracion) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n b x y L : ℕ} {I : Finset ℕ},
      0<x → 0<y → x<2^b → y<2^b → iterar n x≠iterar n y →
      0<L → Cubre (Distinta x y) n L I →
      a*(n/(b+L)).log2≤I.card+E := by
  obtain ⟨C,hC,hp⟩ := prefijo hs (6*a)
  refine ⟨a*((17*C).log2+1),?_⟩
  intro n b x y L I hx hy hb hh hn hL hc
  have hw := longitud hp hC (by omega) hx hy hb hh hn hL hc le_rfl
  have hu : b+C*L ≤ C*(b+L) := by
    rw [mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left b hC) _
  have hd := dividir_ancho (show 0<b+L by omega) (hw.trans (Nat.mul_le_mul_left _ hu))
  exact absorber ha hd (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

#check escalas
#print axioms escalas
end Camaleonas.Intervalos
