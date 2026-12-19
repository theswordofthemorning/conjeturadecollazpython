import PlazoVariable

/-!
  Ampliación de Pace.above y Pace.below de Banthia. Los pasos y
  los términos iniciales varían con N dentro de un presupuesto común.
-/
namespace RelojComun
open Finset Filter Topology CollatzLocal Descent Power Pace Rival Slide
open CollatzPosDens.Level.FixedTime Salidas Longitud Raices IgualdadIdentitaria
open scoped Classical
noncomputable section
local notation "clk" => CollatzLocal.Power.clock
variable {u z x y a b c d i j k m t q s r C H B N M : ℕ} {α β δ ε : ℝ}
open CollatzLocal.Five

theorem arriba (ha : 1<speed*α) (hb : 1<3*speed*β) :
    Todas (Deadline α β) (atomo 1) := by
  let η := min (speed*α-1) (3*speed*β-1)
  have hη : 0<η := lt_min (by linarith) (by linarith)
  have ha' : 1+η≤speed*α := by linarith only [show η≤speed*α-1 from min_le_left ..]
  have hb' : 1+η≤3*speed*β := by linarith only [show η≤3*speed*β-1 from min_le_right ..]
  have h : Todas LlegaA1 (atomo 1) := by
    have hL := por_clase (color_estable (·=1)) (Raices.limite (·=1))
    apply Longitud.acerca (regularidad hη) hL
    intro x _
    rw [llega_a_1_iff]
    exact ⟨by rintro ⟨m,_,rfl,h⟩;exact h,fun hv => ⟨1,uno,rfl,hv⟩⟩
  refine Longitud.acerca (regularidad hη) h ?_
  exact fun x hx => (establece x).trans ⟨fits ha' hb' hx,Deadline.settles⟩

theorem abajo (ha : 0≤α) (hb : 0≤β) (h : speed*α<1 ∨ 3*speed*β<1) :
    Todas (Deadline α β) 0 := by
  obtain ⟨ε,he,hd⟩ : ∃ ε : ℝ, 0<ε ∧ (speed*α<1-ε ∨ 3*speed*β<1-ε) := by
    rcases h with h|h
    · exact ⟨(1-speed*α)/2,by linarith,.inl (by linarith)⟩
    exact ⟨(1-3*speed*β)/2,by linarith,.inr (by linarith)⟩
  refine Longitud.acerca (U:=fun _ => False) (regularidad he) ?_
    (fun _ h => ⟨False.elim,fun d => misses ha hb hd h d⟩)
  intro ε hε
  refine ⟨1,by decide,Eventually.of_forall fun _ _ _ _ _ _ => ?_⟩
  simpa [mide,proportion] using hε

theorem gratis : Todas Banda.Cumple (atomo 1) :=
  arriba (α:=10.42818) (β:=3.47606) (by linarith only [speed_bounds.1])
    (by linarith only [speed_bounds.1])

theorem pago (h : ∀ X≥512, X≤H*(clockBand X).card)
    (hh : 1≤H) (hn : 512≤N) (hs : Hasta (freno 1) H N M b) :
    N ≤ 2*H*cantidadAP (Deadline 10.42819 3.47607) N M b := by
  refine efectivo ambas (by unfold freno;omega) hh hs ?_
  intro X hx
  refine (h X (hn.trans hx)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  rw [Banda.version]
  intro i hi
  obtain ⟨h1,_,_,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h1,h2⟩

#print axioms arriba
#print axioms abajo
#print axioms gratis
#print axioms pago
end
end RelojComun
