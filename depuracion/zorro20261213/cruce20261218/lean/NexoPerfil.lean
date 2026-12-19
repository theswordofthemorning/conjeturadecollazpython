import NexoReloj

/-! Los orígenes conectados comparten la parte posterior del perfil
  clásico con los dos relojes desplazados. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
variable {y s H : ℕ} {δ : ℝ}
local notation "clk" => CollatzLocal.Power.clock

theorem Nexo.piso (hc : 1≤C) (h : Nexo C u z) : u≤z*z := by
  obtain ⟨d,_,hz,hu,_⟩ := h
  exact hu.trans (Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left d hc)).trans hz))

theorem Corta.lleva (h : Corta C δ) (hn : Nexo C u z)
    (hx : Lands u H (δ*Real.log u)) : Lands z H (4*δ*Real.log z) := by
  obtain ⟨d,hu,hz,h1,h2,j,hj,k,hk,e⟩ := hn
  obtain ⟨t,ht,hq,hf⟩ := hx
  have hj' := cuenta_reloj u hj
  have hk' := cuenta_reloj z hk
  have ha : 3*(clk u j:ℝ) ≤ δ*Real.log u := by
    have hm := Nat.cast_le (α:=ℝ) |>.mpr hj'
    push_cast at hm
    linarith only [h.paga hu,hm,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (Seleccion.reloj_bajo hq ha h.2.1)
  refine ⟨s+clk z k,(igual_reloj e s).symm.trans_lt ht,?_,?_⟩
  · simpa only [zero_add] using h.traduce (s:=s+clk z k) (i:=s+clk u j) hu hz h1 h2
      (by omega) (by omega) 0 (by rw [zero_add];exact hq)
  intro i hi
  rcases le_total i (clk z k) with he|he
  · have hp : 0<z := lt_of_lt_of_le (by positivity) hz
    obtain ⟨h3,h4⟩ := Seleccion.antes hp i
    have hm := Nat.cast_le (α:=ℝ) |>.mpr (he.trans hk')
    push_cast at hm
    exact ⟨h3,h4.trans (by linarith only [h.paga hz,hm,Nat.cast_nonneg (α:=ℝ) d])⟩
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' he
  obtain ⟨hp,hs⟩ := hf (b+clk u j) (by omega)
  rw [←igual_reloj e b]
  exact ⟨hp,h.traduce hu hz h1 h2 (by omega) (by omega) _ hs⟩

def Valida (C : ℕ) (V : ℕ → Prop) (u : ℕ) := ∀ z, Nexo C u z → V z

theorem perfil (he : 0<ε)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ z : ℕ in atTop,
      Lands z (2^(312*j)) (ε*Real.log z) → V z) : Todas V 1 := by
  let δ := min (1/4) (ε/4)
  have hδ : 0<δ := by unfold δ; positivity
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (8/(δ*Real.log 2))
  have h1 : 1≤C := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hC)
  have hc : Corta C δ := ⟨hδ,min_le_left ..,h1,
    by linarith only [(div_lt_iff₀ (by positivity : 0<δ*Real.log 2)).mp hC]⟩
  refine llena (U:=Valida C V) (fun x y e f => f _ e) h1 ?_
  refine by_landing ?_
  filter_upwards [radius_small hδ,h] with j hj ha
  obtain ⟨B,hB⟩ := eventually_atTop.mp ha
  filter_upwards [hj,eventually_ge_atTop (B*B)] with u hu hb
  rintro ⟨t,ht,hs,hf⟩ z hz
  have hp : B ≤ z := by
    by_contra! h
    exact (Nat.mul_self_lt_mul_self h).not_ge (hb.trans (hz.piso h1))
  apply hB z hp
  have h' : Lands u (2^(312*j)) (δ*Real.log u) :=
    ⟨t,ht,hs.trans hu,fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans hu⟩⟩
  have v : 4*δ*Real.log z ≤ ε*Real.log z :=
    mul_le_mul_of_nonneg_right (by linarith only [show δ≤ε/4 from min_le_right ..])
      (Real.log_natCast_nonneg z)
  obtain ⟨t,ht,hs,hf⟩ := hc.lleva hz h'
  exact ⟨t,ht,hs.trans v,fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans v⟩⟩

end
#print axioms Nexo.piso
#print axioms Corta.lleva
#print axioms perfil
end Longitud
