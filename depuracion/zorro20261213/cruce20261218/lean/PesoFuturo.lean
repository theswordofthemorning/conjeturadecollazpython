import MinimoFuturo
import TodasLargas

/-!
  La ley del valor mínimo visitado tiene átomos exactamente en
  los impares unidad que no bajan. Un mínimo divisible por tres
  puede ocurrir, pero en un conjunto de densidad cero.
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

theorem existe_peso (b : ℕ) : ∃ p : ℝ, CommonDensity (fun x => minimo x=b) p := by
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density (M:=b+1) (F:=fun x => minimo x=b) (estable b)
  exact ⟨p,hp⟩

def peso (b : ℕ) := (existe_peso b).choose

theorem fijo (b : ℕ) : CommonDensity (fun x => minimo x=b) (peso b) :=
  (existe_peso b).choose_spec

theorem largo (b : ℕ) : Longitud.Todas (fun x => minimo x=b) (peso b) :=
  Longitud.progresiones (estable b) (fijo b)

theorem nn (b : ℕ) : 0≤peso b :=
  ge_of_tendsto (fijo b 1 0 (by decide)) (Eventually.of_forall fun _ => by positivity)

theorem necesario (hb : 0<peso b) : Bottom b := by
  have ht := fijo b 2 (b*2+1) (by decide)
  have he : ∃ i, minimo (2*i+(b*2+1))=b := by
    by_contra! hn
    have hv (N : ℕ) : #{i∈range N | minimo (2*i+(b*2+1))=b}=0 := by simp [hn]
    simp only [hv,Nat.cast_zero,zero_div] at ht
    exact hb.ne' (tendsto_nhds_unique ht tendsto_const_nhds)
  obtain ⟨i,hi⟩ := he
  obtain ⟨h,hu⟩ := site_possible (Nat.odd_iff.mpr (by omega)) (by omega)
    le_rfl (entrada.mp hi).1
  exact unidad (by omega) hu hi

def precio (b : ℕ) := 2^424738*b
def inicio (b : ℕ) := 2^841393*b

theorem en_banda {Q : ℕ → Prop} (hr : x∈range N) (hl : N<3*x) (ho : Odd x) (h : Q x) :
    x∈BandaComun.intervalo Q N := mem_filter.mpr ⟨hr,hl,ho,h⟩

theorem intervalo (datos : Datos) (hb : Bottom b) (hn : inicio b≤N) :
    N ≤ precio b * (BandaComun.intervalo (fun x => minimo x=b) N).card := by
  refine (datos.fondo hb hn).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  obtain ⟨hr,hl,ho,_⟩ := mem_filter.mp hx
  exact en_banda hr hl ho (desde_fondo hx)

theorem cota (datos : Datos) (hb : Bottom b) : 3 ≤ (precio b:ℝ)*peso b := by
  apply BandaComun.inferior (fijo b)
  filter_upwards [eventually_ge_atTop (inicio b)] with N hn
  exact intervalo datos hb hn

theorem soporte (datos : Datos) : 0<peso b ↔ Bottom b :=
  ⟨necesario,fun hb => pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (cota datos hb)) (Nat.cast_nonneg _)⟩

theorem ausente (hb : ¬Bottom b) : peso b=0 :=
  le_antisymm (le_of_not_gt (fun h => hb (necesario h))) (nn b)

#print axioms fijo
#print axioms largo
#print axioms necesario
#print axioms cota
#print axioms soporte
end
end Futuro
