import TresResultados
import BandaReloj
import Level.Descent.Times.Results

/-!
  Nexo y las primeras visitas al 1. Las estimaciones son sobre
  el mismo punto de cruce en T en ambas trayectorias.
-/
namespace RelojComun
open Finset Filter Topology CollatzLocal Descent Power Pace Rival Slide
open CollatzPosDens.Level.FixedTime Salidas Longitud Raices IgualdadIdentitaria
open scoped Classical
noncomputable section
local notation "clk" => CollatzLocal.Power.clock
variable {u z x y a b c d i j k m t q s r C H B N M : ℕ} {α β δ ε : ℝ}

theorem primero_unico {g : ℕ → ℕ} (h : First g x i) (h' : First g x j) : i=j :=
  Nat.le_antisymm (le_of_not_gt fun ht => h.2 _ ht h'.1)
    (le_of_not_gt fun ht => h'.2 _ ht h.1)

theorem grande (hu : 2^(freno 1*d)≤u) (hj : j<d) : 1<tmap^[j] u := by
  have hv : clk u j < 2*d := lt_of_le_of_lt (cuenta_reloj u (le_refl j)) (by omega)
  have ht := previo hu hv
  rw [ordinary] at ht
  exact ht

theorem sigue (he : iterar j u=iterar k z) (i : ℕ) :
    tmap^[j+i] u=tmap^[k+i] z := by
  rw [Nat.add_comm j,Nat.add_comm k,Function.iterate_add_apply,
    Function.iterate_add_apply]
  have he' : tmap^[j] u=tmap^[k] z :=
    (RelojesLibres.recorrido j u).trans (he.trans (RelojesLibres.recorrido k z).symm)
  rw [he']

theorem cruza (hu : 2^(freno 1*d)≤u) (hz : 2^(freno 1*d)≤z)
    (hj : j≤d) (hk : k≤d) (he : iterar j u=iterar k z) (ht : First tmap u t) :
    ∃ i : ℕ, t=j+i ∧ First tmap z (k+i) := by
  have hj' : j≤t := le_of_not_gt fun h => (grande hu (h.trans_le hj)).ne ht.1.symm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj'
  refine ⟨i,rfl,(sigue he i).symm.trans ht.1,?_⟩
  intro v hv
  rcases lt_or_ge v k with h|h
  · exact (grande hz (h.trans_le hk)).ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [←sigue he n]
  exact ht.2 _ (by omega)

theorem cuentas (hj : j≤d) (hk : k≤d) (he : iterar j u=iterar k z) (i : ℕ) :
    clk u (j+i)≤clk z (k+i)+2*d ∧ clk z (k+i)≤clk u (j+i)+2*d ∧
    oddCount u (j+i)≤oddCount z (k+i)+d ∧ oddCount z (k+i)≤oddCount u (j+i)+d := by
  have h1 := Slide.count_le u j
  have h2 := Slide.count_le z k
  unfold CollatzLocal.Power.clock
  rw [Slide.joint,Slide.joint (x:=z) (i:=k) (j:=i),
    RelojesLibres.recorrido,RelojesLibres.recorrido,he]
  omega

#print axioms primero_unico
#print axioms grande
#print axioms sigue
#print axioms cruza
#print axioms cuentas
end
end RelojComun
