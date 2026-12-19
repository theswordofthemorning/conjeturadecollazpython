import VentanaRecorrida

/-!
  Para cada estado alcanzado en fecha de récord pagamos a lo sumo
  el precio de su fibra. En el test sólo se requieren los bits que
  aún tiene ese estado, con el mismo parámetro h del origen grande.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

theorem octava {P : ℕ → Prop} (hp : Ley b P u)
    (hs : ∀ x ∈ S, 0<x ∧ rango x=b ∧ P x) : harm S ≤ u := by
  let U := S.image fun x => x-2^b
  have hu : U ⊆ {y∈range (2^b) | P y} := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hr,hp'⟩ := hs x hx
    obtain ⟨ha,hb⟩ := rank_bounds hl hr
    rw [pow_succ] at hb
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), (hp.1 1 _).mp ?_⟩
    rwa [mul_one,Nat.add_sub_of_le ha]
  have he : U.card=S.card := by
    refine card_image_iff.mpr ?_
    intro x hx y hy e
    have := (rank_bounds (hs x hx).1 (hs x hx).2.1).1
    have := (rank_bounds (hs y hy).1 (hs y hy).2.1).1
    dsimp at e
    omega
  have h0 := card_le_card hu
  rw [he] at h0
  refine le_trans ?_ hp.2
  calc
    _ ≤ ∑ _x∈S, 1/(2:ℝ)^b := by
      apply sum_le_sum
      intro x hx
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (rank_bounds (hs x hx).1 (hs x hx).2.1).1)
    _ ≤ _ := by
      rw [proporcion,sum_const,nsmul_eq_mul,mul_one_div]
      gcongr

namespace Medida
variable {M : Medida} {C : ℝ}

def tarifa (C : ℝ) (h b : ℕ) := C*((b:ℝ)+1)^2/2^(16*h)

structure Ensayo (M : Medida) (C : ℝ) : Prop where
  pos : 0≤C
  detecta : ∀ h b, ∃ P, Ley b P (tarifa C h b) ∧
    ∀ z, rango z=b → ¬M.Ajuste h z → P z

theorem Ensayo.ventanas (hc : M.Ensayo C) (hs : ∀ x∈S,
    10000≤x ∧ rango x≤H+13 ∧ ¬M.Ajuste h x) :
    harm S ≤ ((H:ℝ)+14)*tarifa C h (H+13) := by
  let U := range (H+14)
  rw [show (H:ℝ)+14=(U.card:ℝ) by simp [U]]
  refine harm_total rango (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hs x hx).2.1)) ?_
  intro b hb
  obtain ⟨P,hp,he⟩ := hc.detecta h b
  refine (octava hp ?_).trans ?_
  swap
  · unfold tarifa
    have := hc.pos
    have hr := mem_range.mp hb
    have hh : b≤H+13 := by omega
    gcongr
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  obtain ⟨ha,_,hn⟩ := hs x hx
  exact ⟨by omega,ht,he x ht hn⟩

theorem Ensayo.carga (hc : M.Ensayo C) (hs : ∀ x∈S, x<2^H ∧ ¬M.Apto h x) :
    harm S ≤ (14900*(H:ℝ)+1)*(14900*(H:ℝ)+1)*10002*
      (((H:ℝ)+14)*tarifa C h (H+13)) := by
  refine cobro (by positivity) (fun _ h => hc.ventanas h) ?_
  intro x hx
  obtain ⟨hh,hf⟩ := hs x hx
  unfold Apto at hf
  push Not at hf
  obtain ⟨t,ht,hz,he⟩ := hf
  have hr : rango (advance x t) ≤ H+13 := by
    have hi := proyeccion ht
    have hm := Nat.pow_log_le_self 2 (show advance x t ≠ 0 by omega)
    have h0 : 0 < 2^H := by positivity
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [pow_add]
    change 2^rango (advance x t) ≤ advance x t at hm
    omega
  refine ⟨_,hz,⟨hz,hr,he⟩,hh,t,ht,rfl,?_⟩
  have ha : (oddCount x t:ℝ) ≤ t := by exact_mod_cast count_le x t
  have hb : (t:ℝ) ≤ 14900*H := by exact_mod_cast hasta hh (by omega) ht
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,Nat.cast_nonneg (α:=ℝ) (oddCount x t)]
end Medida

#print axioms octava
#print axioms Medida.Ensayo.ventanas
#print axioms Medida.Ensayo.carga
end
end Baile.Ruta
