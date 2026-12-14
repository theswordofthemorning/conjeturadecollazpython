/- Sumar en cada lado con las mismas marcas. Un lado puede ser bajo
   aunque el correspondiente del otro no lo sea. -/
import TramosMitad
import BandasMitad
namespace Camaleonas
open Salidas TresUnos Real Finset
variable {l x y : ℕ}

theorem MediaCorta.cargos (h : MediaCorta l x y) :
    ∑ i ∈ range (2*l), cargo (iterar i x) ≤ 2*(82-pliegue l)*(65*19) := by
  have lado (z : ℕ) (hz : ∀ i, 2^71≤ iterar i z)
      (hs : ∀ {i}, Bajo l z i → bajoPar l x y i) :
      ∑ i ∈ range l, cargo (iterar i z) ≤ (82-pliegue l)*(65*19) :=
    suma_por_marcas 65 (marcaMedia l x y) hz
      (fun hi hj hij he => h.igual (hs hi) (hs hj) hij he)
      (fun hi => h.etiqueta (hs hi))
  have hx := lado x h.piso (fun hi => ⟨hi.1,Or.inl hi.2⟩)
  have hy := lado y (fun i => by rw [←h.ida,←sumar]; exact h.piso _) (fun hi => ⟨hi.1,Or.inr hi.2⟩)
  rw [two_mul,sum_range_add]
  simp only [sumar l,h.ida]
  rw [mul_assoc 2,two_mul]
  exact Nat.add_le_add hx hy

theorem MediaCorta.ponderar (h : MediaCorta l x y) (ho : x%2=1) :
    27*2^71*brechaCiclo (2*l) (peso (2*l) x) ≤
      2*((82-pliegue l:ℕ):ℝ)*(65*19)+(2*l:ℝ)*(9/2^59) := by
  have hx : 2^71≤x := h.piso 0
  rw [(vuelta_log (by omega) h.rot.longitud h.rot.vuelta ho).1,mul_sum]
  have hp := sum_le_sum (s:=range (2*l)) (fun i _ => cota_ponderada (h.piso i))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hp
  apply le_trans hp
  exact add_le_add_left (by exact_mod_cast h.cargos) _

set_option maxRecDepth 4096 in
theorem MediaCorta.excepcion (h : MediaCorta l x y) :
    l<7354673373747273033 ∨ peso (2*l) x%2=1 := by
  by_cases hs : desacuerdos l x y=81
  · right
    rw [h.paridad,hs]
  have hd := h.pocos
  have ht := h.tramo (s:=80) h.origen (Nat.zero_le l) le_rfl (by omega)
  have : plazoD 195 80<7354673373747273033 := by decide +kernel
  left
  omega

theorem cuatro_rangos {q : ℕ} (hp : 0<brechaCiclo (2*l) q) (hl : l<10^19)
    (he : l<7354673373747273033 ∨ q%2=1) :
    2*((82-pliegue l:ℕ):ℝ)*(65*19)+(2*l:ℝ)*(9/2^59) < 27*2^71*brechaCiclo (2*l) q := by
  obtain ⟨_,_,ha,hb,hc,hd⟩ := bandas_mitad l q hp
  have ht : (l:ℝ)<10^19 := by exact_mod_cast hl
  unfold pliegue
  split
  · rename_i hv
    norm_num
    linarith [hd hv]
  split
  · rename_i hv
    norm_num
    linarith [hc hv]
  split
  · rename_i hv
    norm_num
    linarith [hb hv]
  norm_num
  linarith [ha hl he]

#print axioms MediaCorta.cargos
#print axioms MediaCorta.ponderar
#print axioms MediaCorta.excepcion
#print axioms cuatro_rangos
end Camaleonas
