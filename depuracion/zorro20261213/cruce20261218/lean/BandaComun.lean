import PadresCompletos

/-!
  Fórmula exacta para la banda impar N/3 < y < N.
  Si la frecuencia entre los impares tiende a p, la de la banda
  relativa a N tiende a p/3.
-/
namespace Raices.BandaComun
open Finset Filter Topology CollatzLocal
open scoped Classical
variable {F : ℕ → Prop} {p : ℝ} {N H : ℕ}

noncomputable def impares (F : ℕ → Prop) (M : ℕ) :=
  (range M).filter (fun i => F (2*i+1))

noncomputable def intervalo (F : ℕ → Prop) (N : ℕ) :=
  (range N).filter fun x => N<3*x ∧ Odd x ∧ F x

theorem exacta (N : ℕ) :
    #(intervalo F N) + #(impares F ((N+3)/6)) = #(impares F (N/2)) := by
  let V := (impares F (N/2)).filter (fun i => N < 3*(2*i+1))
  have hc : intervalo F N = V.image (fun i => 2*i+1) := by
    ext x
    simp only [intervalo,mem_filter,mem_range,mem_image,V,impares]
    constructor
    · rintro ⟨hx,hx',ho,ho₁⟩
      have hy := Nat.odd_iff.mp ho
      have he : 2*(x/2)+1 = x := by omega
      refine ⟨x/2,⟨⟨by omega,?_⟩,by omega⟩,he⟩
      rwa [he]
    · rintro ⟨i,⟨⟨hi,h⟩,h'⟩,rfl⟩
      have ho : Odd (2*i+1) := Nat.odd_iff.mpr (by omega)
      exact ⟨by omega,h',ho,h⟩
  have he : ((impares F (N/2)).filter fun i => ¬ N < 3*(2*i+1)) = impares F ((N+3)/6) := by
    ext i
    simp only [impares,mem_filter,mem_range]
    exact ⟨fun h => ⟨by omega,h.1.2⟩,fun h => ⟨⟨by omega,h.2⟩,by omega⟩⟩
  rw [hc,card_image_of_injective _ (by intro i j h; dsimp at h; omega),← he]
  exact card_filter_add_card_filter_not _

theorem escala (comun : Tendsto (fun M : ℕ => (#(impares F M):ℝ)/M) atTop (𝓝 p)) (d s : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (#(impares F ((n+s)/d)):ℝ)/n) atTop (𝓝 (p / d)) := by
  let g (n : ℕ) := (n+s)/d
  have h : Tendsto g atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr (hn.trans (Nat.le_add_right _ _))
  have hc : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 (1/(d:ℝ))) := by
    have a := tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(1:ℝ))
    have b := (tendsto_const_nhds (x:=(d:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have c := (tendsto_const_nhds (x:=(s:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have lo := (a.sub b).div_const (d:ℝ)
    have hi := (a.add c).div_const (d:ℝ)
    rw [sub_zero] at lo
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have he : (n:ℝ) < g n*(d:ℝ)+d := by
        have hf := Nat.div_add_mod (n+s) d
        have ht := Nat.mod_lt (n+s) hd
        exact_mod_cast (show n < g n*d+d by unfold g; rw [Nat.mul_comm]; omega)
      field_simp
      linarith
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have he : g n*(d:ℝ) ≤ (n:ℝ)+s := by exact_mod_cast Nat.div_mul_le_self (n+s) d
      field_simp
      linarith
  have v := (comun.comp h).mul hc
  rw [← mul_div_assoc,mul_one] at v
  refine v.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  change (#(impares F (g n)):ℝ)/g n*((g n:ℝ)/n) = (#(impares F (g n)):ℝ)/n
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem limite_banda (comun : Tendsto (fun M : ℕ => (#(impares F M):ℝ)/M) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => (#(intervalo F N):ℝ)/N) atTop (𝓝 (p/3)) := by
  have h := (escala comun 2 0 (by decide)).sub (escala comun 6 3 (by decide))
  norm_num at h
  rw [show p/2 - p/6 = p/3 by ring] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [← sub_div, ← exacta, Nat.cast_add, add_sub_cancel_right]

theorem inferior (h : Ceiling.CommonDensity F p)
    (hh : ∀ᶠ N : ℕ in atTop, N ≤ H * #(intervalo F N)) : 3 ≤ (H:ℝ)*p := by
  have hv := limite_banda (F:=F) (p:=p) (h 2 1 (by decide))
  have he : 1 ≤ (H:ℝ) * (p/3) := by
    apply ge_of_tendsto (hv.const_mul (H:ℝ))
    filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with N hn hp
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hn
  linarith only [he]

#print axioms exacta
#print axioms escala
#print axioms limite_banda
#print axioms inferior
end Raices.BandaComun
