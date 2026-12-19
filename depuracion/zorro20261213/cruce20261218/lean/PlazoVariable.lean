import DoblePlazo

/-!
  Para cualquier holgura fija, ambos primeros tiempos se concentran
  también en progresiones de paso y término inicial móviles.
-/
namespace RelojComun
open Finset Filter Topology CollatzLocal Descent Power Pace Rival Slide
open CollatzPosDens.Level.FixedTime Salidas Longitud Raices IgualdadIdentitaria
open scoped Classical
noncomputable section
local notation "clk" => CollatzLocal.Power.clock
variable {u z x y a b c d i j k m t q s r C H B N M : ℕ} {α β δ ε : ℝ}

theorem establece (x : ℕ) : LlegaA1 x ↔ Settles x := by
  simp only [LlegaA1,reloj,Settles,Visits]

theorem perfil_tres (hc : Corta C δ) (hu : 2^(C*d)≤u) (hz : 2^(C*d)≤z)
    (h1 : u≤2^d*z) (h2 : z≤2^d*u) (hi : i≤s+2*d) (hs : s ≤ i+2*d)
    (he : |speed*i-Real.log u| ≤ δ*Real.log u) :
    |speed*s-Real.log z| ≤ 4*δ*Real.log z := by
  simpa only [zero_add] using hc.traduce hu hz h1 h2 hi hs 0 (by rwa [zero_add])

theorem paso (hc : Corta C δ) (hd : freno 1 ≤ C*2) (he : 4*δ≤ε) :
    Pasa (C*2) (Regular δ) (Regular ε) := by
  intro u z h hv
  have hpu := hv.1
  have hh := Certifica.relacion h
  obtain ⟨d,hu,hz,h1,h2,j,hj,k,hk,hj'⟩ := h
  have hu' := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.mul_le_mul_right d hd)).trans hu
  have hz' := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.mul_le_mul_right d hd)).trans hz
  have hp : 1<z := by
    rcases nulo h1 h2 with e|e
    · exact hpu.trans_eq e
    exact grande hz' e
  refine ⟨hp,fun hs => ?_⟩
  have hv' : Settles u := (establece _).mp ((llega_a_1_iff _).mpr (identicos_trans hh
    ((llega_a_1_iff _).mp ((establece _).mpr hs))))
  obtain ⟨t,q,ht,hq,hc1,hc2⟩ := hv.2 hv'
  obtain ⟨s,r,hs',hr,h3,h4,h5,h6⟩ := precios hu' hz' hj hk hj' ht hq
  rw [Nat.mul_assoc] at hu hz
  have h1' := h1.trans (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide)
    (by omega : d≤2*d)))
  have h2' := h2.trans (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide)
    (by omega : d≤2*d)))
  have hn := mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg z)
  refine ⟨s,r,hs',hr,(perfil_tres hc hu hz h1' h2' (by omega) (by omega) hc1).trans hn,?_⟩
  have heq (n : ℕ) : 3 * speed * n = speed * ((3*n:ℕ):ℝ) := by push_cast;ring
  rw [heq] at hc2 ⊢
  exact (perfil_tres hc hu hz h1' h2' (by omega) (by omega) hc2).trans hn

theorem regularidad (h : 0<ε) : Todas (Regular ε) 1 := by
  let δ := min (1/4) (ε/4)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B,hB⟩ := exists_nat_gt (8/(δ*Real.log 2))
  let C := B + freno 1
  have hu : 0<C := by unfold C freno;omega
  have hm : (B:ℝ) ≤ C := Nat.cast_le.mpr (Nat.le_add_right ..)
  have h' : 8/(δ*Real.log 2) ≤ C := hB.le.trans hm
  have hc : Corta C δ := ⟨hδ,min_le_left ..,hu,by
    linarith only [(div_le_iff₀ (by positivity : 0<δ*Real.log 2)).mp h']⟩
  have he : 4*δ≤ε := by linarith only [show δ≤ε/4 from min_le_right ..]
  exact llena (paso hc (by unfold C;omega) he) (by omega) (Pace.regular hδ)

#print axioms establece
#print axioms perfil_tres
#print axioms paso
#print axioms regularidad
end
end RelojComun
