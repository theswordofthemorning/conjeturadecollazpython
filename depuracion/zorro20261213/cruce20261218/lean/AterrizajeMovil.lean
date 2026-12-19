import RelojMovil

/-! Versión por selección del principio de llegada. El control del reloj
  se transmite antes y después del encuentro de estados de la lista. -/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}
variable {A : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
open CollatzLocal.Slide CollatzLocal.Rival
variable {i t H : ℕ} {δ ε : ℝ}

theorem lleva (hc : 6 ≤ δ*C*Real.log 2) (hδ : 0<δ) (hd : δ≤1/4)
    (hx : 2^(C*k) ≤ x) (hy : x≤y) (hz : y≤3*x)
    (e : juntas k x (0,0) (0,y-x)) (he : Real.log 3 ≤ δ*Real.log x)
    (h : Lands x H (δ*Real.log x)) : Lands y H (2*δ*Real.log y) := by
  obtain ⟨t,ht,hs,hf⟩ := h
  have hu := costo_reloj hc hδ hx
  have hx' : 0<x := lt_of_lt_of_le (by positivity) hx
  have hn := reloj_bajo hs hu hd
  have hl := compara_log hx' hy hz he
  have h1 := mul_le_mul_of_nonneg_left hl.1 hδ.le
  have h2 := mul_nonneg hδ.le (Real.log_natCast_nonneg x)
  have tr (z : ℝ) (v : |z-Real.log x| ≤ δ*Real.log x) :
      |z-Real.log y| ≤ 2*δ*Real.log y := by
    rw [abs_le] at v ⊢
    constructor <;> linarith only [hl.1,hl.2,v.1,v.2,h1,h2]
  refine ⟨t,(al_unirse hy e hn).trans_lt ht,tr _ hs,?_⟩
  intro i hi
  rcases le_total (clock x k) i with hi'|hi'
  · rw [al_unirse hy e hi']
    exact ⟨(hf i hi).1,tr _ (hf i hi).2⟩
  obtain ⟨hp,hq⟩ := antes (hx'.trans_le hy) i
  exact ⟨hp,hq.trans (by linarith only [hu,h1,h2,Nat.cast_le (α:=ℝ) |>.mpr hi'])⟩

def Recibe (C : ℕ) (V : ℕ → Prop) (x : ℕ) :=
  ∀ y k, 2^(C*k) ≤ x → x ≤ y → y ≤ 3*x → juntas k x (0,0) (0,y-x) → V y

theorem por_llegada (he : 0<ε)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ y : ℕ in atTop,
      Lands y (2^(312*j)) (ε*Real.log y) → V y) : Uniforme V 1 := by
  let δ := min (1/4) (ε/2)
  have hδ : 0<δ := by unfold δ; positivity
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (6/(δ*Real.log 2))
  have hc : 6 ≤ δ*C*Real.log 2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0<δ*Real.log 2)).mp hC]
  have h1 : 1≤C := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hC)
  refine llena h1 (U:=Recibe C V) (fun x y k hx hy hz e f => f y k hx hy hz e) ?_
  refine by_landing ?_
  filter_upwards [radius_small hδ,h] with j hj ha
  obtain ⟨B,hB⟩ := eventually_atTop.mp ha
  filter_upwards [hj,Lector.crece.eventually (eventually_ge_atTop (Real.log 3/δ)),
    eventually_ge_atTop B] with x hx hu hb
  intro l y k hq hy hz e
  apply hB y (hb.trans hy)
  have z : Real.log 3 ≤ δ*Real.log x := by
    rw [mul_comm]; exact (div_le_iff₀ hδ).mp hu
  have h' : Lands x (2^(312*j)) (δ*Real.log x) := by
    obtain ⟨t,ht,hs,hf⟩ := l
    exact ⟨t,ht,hs.trans hx,fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans hx⟩⟩
  have v : 2*δ*Real.log y ≤ ε*Real.log y :=
    mul_le_mul_of_nonneg_right (by linarith only [show δ≤ε/2 from min_le_right ..])
      (Real.log_natCast_nonneg y)
  obtain ⟨t,ht,hs,hf⟩ := lleva hc hδ (min_le_left ..) hq hy hz e z h'
  exact ⟨t,ht,hs.trans v,fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans v⟩⟩

end
#print axioms lleva
#print axioms por_llegada
end Seleccion
