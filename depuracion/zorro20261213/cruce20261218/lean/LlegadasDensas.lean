import UmbralCorto
import BandaComun

/-!
  Versión cuantitativa de Level.Descent.Landings.MeetingLaw de
  R. Banthia. Se trabaja sobre la banda y se recupera el factor tres.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}
open Filter Topology Raices
variable {π : ℝ} {G : ℕ → Prop}

theorem Datos.primera_ley (datos : Datos) (hb : b ≤ B) :
    ∃ p : ℝ, CommonDensity (AtSite B b) p ∧
      (0 < p ↔ B < 2 * b ∧ ¬ 3 ∣ b) ∧
      (B < 2 * b → ¬ 3 ∣ b → 3 ≤ ((2^424738 * (22*b):ℕ):ℝ)*p) := by
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density (site_stable hb)
  have hl (hB : B<2*b) (hu : ¬3 ∣ b) : 3 ≤ ((2^424738 * (22*b):ℕ):ℝ)*p := by
    apply BandaComun.inferior (F:=AtSite B b) hp
    filter_upwards [eventually_ge_atTop (2^841393*(22*b))] with N hn
    obtain ⟨A,ha,hA⟩ := datos.aterriza hb hB hu hn
    apply hA.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro n h
    obtain ⟨hl,hr,ho,t,ht,_⟩ := ha n h
    exact mem_filter.mpr ⟨mem_range.mpr hr,hl,ho,t,ht⟩
  refine ⟨p,hp,⟨?_,?_⟩,hl⟩
  · intro hpos
    by_contra h
    have hn (i : ℕ) : ¬AtSite B b (2*i+(B*2+1)) :=
      fun hi => h (site_possible (Nat.odd_iff.mpr (by omega)) (by omega) hb hi)
    have ht := hp 2 (B*2+1) (by decide)
    have he (N : ℕ) : #{i∈range N | AtSite B b (2*i+(B*2+1))}=0 := by simp [hn]
    simp only [he,Nat.cast_zero,zero_div] at ht
    exact hpos.ne' (tendsto_nhds_unique ht tendsto_const_nhds)
  · rintro ⟨hB,hu⟩
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (hl hB hu))
      (Nat.cast_nonneg _)

theorem Datos.cita (datos : Datos) (hx : 0<x) (hs : ∀ j : ℕ, M≤collatz^[j] x) :
    ∃ b, M ≤ b ∧ b ≤ rim x ∧ Bottom b ∧ (∃ j : ℕ, collatz^[j] x=b) ∧
      ∀ N, 2^841393*b≤N → N ≤ 2^424738*b*(arrivals b N).card := by
  obtain ⟨b,hb,ht,j,hj⟩ := orbit_point hx
  exact ⟨b,(hs j).trans_eq hj,hb,ht,⟨j,hj⟩,fun _ => datos.fondo ht⟩

theorem Datos.reunir (datos : Datos) (hx : 0<x) (hs : ∀ j : ℕ, M≤collatz^[j] x) :
    ∃ p : ℝ, CommonDensity (Joins M x) p ∧ 0<p ∧ 3 ≤ ((2^424738*rim x:ℕ):ℝ)*p := by
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density (joins_stable M x)
  suffices h : 3 ≤ ((2^424738*rim x:ℕ):ℝ)*p from
    ⟨p,hp,pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) h)
      (Nat.cast_nonneg _),h⟩
  obtain ⟨b,hl,hr,_,⟨j,hj⟩,hc⟩ := datos.cita hx hs
  apply BandaComun.inferior (F:=Joins M x) hp
  filter_upwards [eventually_ge_atTop (2^841393*b)] with N hn
  apply (hc N hn).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hr)
  apply card_le_card
  intro n hn
  obtain ⟨hy',hl',ho,hmin,⟨i,_,hit⟩,_⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hy',hl',ho,(fun k => hl.trans (hmin k)),i,j,hit.trans hj.symm⟩

#print axioms Datos.primera_ley
#print axioms Datos.cita
#print axioms Datos.reunir

end
end Ratón.Tronco
