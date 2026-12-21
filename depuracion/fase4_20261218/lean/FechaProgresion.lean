import MarcaPositiva
import PlazoGeneral
import PasoComun

/- El destino x de la inyección ya lleva su marca a la fecha j.
   El prefijo de Cabe tiene longitud constante en la progresión. -/
namespace DosImpares
open Finset Salidas Destino
open scoped Classical
noncomputable section
variable {u r d K b j : ℕ}

def unidades (b j : ℕ) :=
  (range (2^b)).filter fun x => ¬ 3 ∣ x ∧ Marca x j

theorem inyeccion (h : Cabe u r d K) (b j : ℕ) :
    #(unidades b j) ≤ #{t ∈ range (2^(b+K)) | Marca (u*t+r) (d+j)} := by
  let S := (range (2^(b+K))).filter fun t => Marca (u*t+r) (d+j)
  have sub : unidades b j ⊆ S.image (fun t => iterar d (u*t+r)) := by
    intro x hx
    obtain ⟨hx,hu,hm⟩ := mem_filter.mp hx
    obtain ⟨t,ht,e,_⟩ := h x (by by_contra! q; simp [show x=0 by omega] at hu) hu
    have et : iterar d (u*t+r)=x := (RelojesLibres.recorrido _ _).symm.trans e
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,et⟩
    · rw [pow_add,mul_comm]
      have p := Nat.mul_lt_mul_of_pos_left (mem_range.mp hx) (by positivity : 0<2^K)
      omega
    · unfold Marca
      rw [Salidas.sumar,et]
      exact hm
  exact (card_le_card sub).trans card_image_le

def cuota (b j : ℕ) : ℝ := (#(unidades b j):ℝ) / ((2^b:ℕ):ℝ)

theorem contraste (h : Cabe u r d K) (b j : ℕ) :
    cuota b j ≤ (2:ℝ)^K*frecuencia u r (b+K) (d+j) := by
  unfold cuota frecuencia
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  push_cast
  have e : (#(unidades b j):ℝ) ≤
      (#{t ∈ range (2^(b+K)) | Marca (u*t+r) (d+j)}:ℝ) := by
    exact_mod_cast inyeccion h b j
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right e (show (0:ℝ)≤2^b*2^K by positivity)
    _ = _ := by simp only [pow_add (2:ℕ) b K]; ring

theorem intervalo (h : Cabe u r d K) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ b ∈ s, b+K ∈ ancho (d+j)) :
    ∑ b ∈ s, cuota b j ≤ (2:ℝ)^K * ∑ a ∈ ancho (d+j), frecuencia u r a (d+j) := by
  refine (sum_le_sum fun b _ => contraste h b j).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←Finset.sum_image (f:=fun a => frecuencia u r a (d+j))
    (g:=fun b => b+K) (by intro a _ b _ he;exact Nat.add_right_cancel he)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => no_negativa _ _ _ _)
  exact image_subset_iff.mpr hs

#print axioms inyeccion
#print axioms contraste
#print axioms intervalo
end
end DosImpares
