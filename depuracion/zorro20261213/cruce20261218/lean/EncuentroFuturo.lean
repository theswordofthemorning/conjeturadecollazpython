import ReconoceClase

/-!
  Al visitar un conjunto finito con margen en ambos relojes, se
  identifica la clase de un destino fijo y se ve el mínimo futuro.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
variable {A R : ℕ → ℕ}

def acierta (x y a b : ℕ) :=
  (Identicos x y → reconoce x y a b) ∧ menor_visto y a=minimo y

theorem tiempos (x H : ℕ) : ∃ L : ℕ, ∀ y<H,
    (Identicos x y → reconoce x y L L) ∧ ∃ i≤L, collatz^[i] y=minimo y := by
  have h (y : ℕ) : ∃ i j k : ℕ, (Identicos x y → collatz^[i] y=collatz^[j] x) ∧
      collatz^[k] y=minimo y := by
    obtain ⟨k,hk⟩ := fecha y
    by_cases hy : Identicos x y
    · obtain ⟨j,i,hi⟩ := identicos.mp hy
      exact ⟨i,j,k,fun _ => hi.symm,hk⟩
    exact ⟨0,0,k,fun h' => (hy h').elim,hk⟩
  choose i j k h using h
  let L := (range H).sup (fun y => i y+j y+k y)
  refine ⟨L,fun y hy => ?_⟩
  have ht : i y+j y+k y ≤ L := le_sup (f:=fun y => i y+j y+k y) (mem_range.mpr hy)
  exact ⟨fun he => lee.mpr ⟨i y,by omega,j y,by omega,(h y).1 he⟩,k y,by omega,(h y).2⟩

theorem margen (x H : ℕ) : ∃ L : ℕ, ∀ y a b t : ℕ, L≤b → t+L≤a →
    collatz^[t] y<H → acierta x y a b := by
  obtain ⟨L,hL⟩ := tiempos x H
  refine ⟨L,fun y a b t hl ht hb => ?_⟩
  obtain ⟨hc,i,hi,he⟩ := hL _ hb
  constructor
  · intro hh
    have hg : Identicos x (collatz^[t] y) := identicos_trans hh (identicos.mpr ⟨t,0,rfl⟩)
    obtain ⟨u,hu,v,hv,h⟩ := lee.mp (hc hg)
    exact lee.mpr ⟨u+t,by omega,v,by omega,by rw [Function.iterate_add_apply,h]⟩
  rw [observa]
  refine le_antisymm ?_ (inferior y a)
  obtain ⟨d,hd⟩ := fecha y
  rw [←hd]
  rcases le_or_gt d t with hd'|hd'
  · exact observed_le (by omega) _
  apply (observed_le (i:=i+t) (by omega : i+t≤a) y).trans
  rw [Function.iterate_add_apply,he,← Nat.sub_add_cancel hd'.le,Function.iterate_add_apply]
  exact baja _ _

theorem exactitud (x : ℕ) (ha : Lector.Superior A) (hr : Tendsto R atTop atTop) :
    Todas (fun y => acierta x y (A y) (R y)) 1 := by
  obtain ⟨ε,hε,he⟩ := ha
  apply perfil (half_pos hε)
  refine Eventually.of_forall fun j => ?_
  obtain ⟨L,hL⟩ := margen x (2^(312*j))
  have alto := Lector.crece.eventually (eventually_ge_atTop (speed*L/(ε/2)))
  filter_upwards [he,hr.eventually (eventually_ge_atTop L),alto] with y hy hb hq
  rintro ⟨t,ht,ht',_⟩
  refine hL y _ _ t hb ?_ ht
  have u : speed*L ≤ Real.log y*(ε/2) := (div_le_iff₀ (half_pos hε)).mp hq
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ Lector.positiva
  rw [Nat.cast_add,mul_add]
  linarith only [u,(abs_le.mp ht').2,hy]

#print axioms tiempos
#print axioms margen
#print axioms exactitud
end
end Futuro
