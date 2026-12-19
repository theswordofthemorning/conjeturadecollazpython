import PasoComun

/-!
  Se trasladan los dos relojes incluso si la muestra contiene pares.
  El clásico sale del propio origen y el acelerado de su parte impar.
-/
namespace RelojComun
open Finset Filter Topology CollatzLocal Descent Power Pace Rival Slide
open CollatzPosDens.Level.FixedTime Salidas Longitud Raices IgualdadIdentitaria
open scoped Classical
noncomputable section
local notation "clk" => CollatzLocal.Power.clock
variable {u z x y a b c d i j k m t q s r C H B N M : ℕ} {α β δ ε : ℝ}

theorem precios (hu : 2^(freno 1*d)≤u) (hz : 2^(freno 1*d)≤z)
    (hj : j≤d) (hk : k≤d) (he : iterar j u=iterar k z)
    (ht : First collatz u t) (hq : First collatzAccel (oddPart u) q) :
    ∃ s r, First collatz z s ∧ First collatzAccel (oddPart z) r ∧
      t≤s+2*d ∧ s≤t+2*d ∧ q≤r+d ∧ r≤q+d := by
  obtain ⟨a,ha⟩ := Pace.first_hit (x:=u) ⟨t,ht.1⟩
  obtain ⟨i,rfl,hb⟩ := cruza hu hz hj hk he ha
  obtain ⟨hu1,hu2⟩ := clocks ((Nat.two_pow_pos _).trans_le hu) ha
  obtain ⟨hz1,hz2⟩ := clocks ((Nat.two_pow_pos _).trans_le hz) hb
  rw [primero_unico ht hu1,primero_unico hq hu2]
  exact ⟨_,_,hz1,hz2,cuentas hj hk he i⟩

theorem mueve_uno (hu : 2^(freno 1*d)≤u) (hz : 2^(freno 1*d)≤z)
    (h1 : u≤2^d*z) (h2 : z≤2^d*u) (ha : 0≤α) (hab : α≤11)
    (ht : t ≤ ⌊α*Real.log u⌋₊) : t+2*d≤⌊(α+0.00001)*Real.log z⌋₊ := by
  have ht' : t≤⌊α*Real.log ((u:ℝ)/(1:ℕ))⌋₊ := by simpa using ht
  have hv := mueve hu hz h1 (by decide : 0<(1:ℕ)) le_rfl
    ((Nat.two_pow_pos _).trans_le hu) (nulo h1 h2) ha hab ht'
  simpa only [Nat.cast_one,div_one] using hv

theorem plazos (ha : 0≤α) (ha' : α≤11) (hb : 0≤β) (hb' : β≤11) :
    Pasa (freno 1) (Deadline α β) (Deadline (α+0.00001) (β+0.00001)) := by
  rintro u z ⟨d,hu,hz,h1,h2,j,hj,k,hk,he⟩ h
  obtain ⟨a,hae⟩ := first_hit h.settles
  obtain ⟨hc,ho⟩ := clocks ((Nat.two_pow_pos _).trans_le hu) hae
  obtain ⟨s,r,hs,hr,_,hsc,_,hro⟩ := precios hu hz hj hk he hc ho
  obtain ⟨⟨t,ht,ht'⟩,q,hq,hq'⟩ := h
  have ht'' := le_of_not_gt fun h => hc.2 t h ht'
  have hq'' := le_of_not_gt fun h => ho.2 q h hq'
  exact ⟨⟨s,le_trans (by omega) (mueve_uno hu hz h1 h2 ha ha' ht),hs.1⟩,
    r,le_trans (by omega) (mueve_uno hu hz h1 h2 hb hb' hq),hr.1⟩

theorem ambas :
    Pasa (freno 1) Banda.Cumple (Deadline 10.42819 3.47607) := by
  have h := plazos (by norm_num : (0:ℝ)≤10.42818) (by norm_num)
    (by norm_num : (0:ℝ)≤3.47606) (by norm_num)
  rw [show (10.42818:ℝ)+0.00001=10.42819 by norm_num,
    show (3.47606:ℝ)+0.00001=3.47607 by norm_num] at h
  exact h

#print axioms precios
#print axioms mueve_uno
#print axioms plazos
#print axioms ambas
end
end RelojComun
