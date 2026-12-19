import TarifaVentana

/- Suma de todo el peso, sin elegir de antemano la ventana. -/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

namespace Medida
variable {M : Medida} {C : ℝ}

def capital (C : ℝ) := 14901^2*10002*15^3*4^5*C
def factura (C : ℝ) (h : ℕ) := cuenta h + capital C*(1/64)^h

theorem Ensayo.malos (hc : M.Ensayo C)
    (hs : ∀ x ∈ S, x < 2^Ritmo.base (h+1) ∧ ¬M.Apto h x) :
    harm S ≤ capital C*(1/64)^h := by
  have hh : (1:ℝ) ≤ Ritmo.base (h+1) := by
    exact_mod_cast (show 1 ≤ Ritmo.base (h+1) by unfold Ritmo.base; exact Nat.one_le_pow _ _ (by decide))
  have hv : (Ritmo.base (h+1):ℝ)+14 ≤ Ritmo.base (h+1)*15 := by linarith
  have := hc.pos
  refine (hc.carga hs).trans ?_
  unfold tarifa
  rw [Nat.cast_add,Nat.cast_ofNat,add_assoc (Ritmo.base (h+1):ℝ) 13,show (13:ℝ)+1=14 by norm_num]
  calc
    _ ≤ (14901*(Ritmo.base (h+1):ℝ))*(14901*Ritmo.base (h+1))*10002*
         ((Ritmo.base (h+1)*15)*(C*(Ritmo.base (h+1)*15)^2/2^(16*h))) := by
      gcongr <;> exact cota1 _
    _ = _ := by
      rw [Ritmo.base,Nat.cast_pow,Nat.cast_ofNat,pow_succ,capital,pow_mul (2:ℝ),
        show (1:ℝ)/64=4^5/2^16 by norm_num,div_pow,pow_right_comm 4 5]
      ring

def fallaM (M : Medida) (x : ℕ) := ¬ M.Normal x

theorem Ensayo.banda (hc : M.Ensayo C) (hh : 1≤h) :
    ∑ x ∈ Ico (Ritmo.inicio h) (Ritmo.inicio (h+1)), costeQ M.fallaM x ≤ factura C h := by
  let V := (Ico (Ritmo.inicio h) (Ritmo.inicio (h+1))).filter M.fallaM
  rw [show (∑ x ∈ Ico (Ritmo.inicio h) (Ritmo.inicio (h+1)), costeQ M.fallaM x) = harm V
    from by simp only [costeQ,←sum_filter,V,harm], harm_parts V (M.Apto h),factura,add_comm,add_comm (cuenta h)]
  refine add_le_add (hc.malos ?_) ?_
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp (mem_filter.mp ha).1).2,hb⟩
  rw [harm_parts _ (Limpio h),Ritmo.cuenta,add_comm]
  refine add_le_add (malos1 ?_) (malos2 hh ?_)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp (mem_filter.mp (mem_filter.mp ha).1).1).2,hb⟩
  intro x hx
  obtain ⟨ha,hf⟩ := mem_filter.mp hx
  obtain ⟨he,hq⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp he).1
  exact ⟨hu,hf,fun hg => (mem_filter.mp he).2 (convierte hh hl hf hg hq)⟩

theorem Ensayo.bloques (hc : M.Ensayo C) (n : ℕ) :
    ∑ x ∈ range (Ritmo.inicio (1+n)), costeQ M.fallaM x ≤
      (∑ x ∈ range (Ritmo.inicio 1), costeQ M.fallaM x) + ∑ i ∈ range n, factura C (1+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : Ritmo.inicio (1+n) ≤ Ritmo.inicio (1+n+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [←Nat.add_assoc,←sum_range_add_sum_Ico _ hle,sum_range_succ,←add_assoc]
    exact add_le_add ih (hc.banda (by omega))

theorem Ensayo.serie (hc : M.Ensayo C) : Summable (costeQ M.fallaM) := by
  have hv : 0 ≤ capital C := by have := hc.pos;unfold capital;positivity
  have ht : Summable (factura C) :=
    suma.add ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/64)
      (by norm_num)).mul_left (capital C))
  have hs : Summable (fun i : ℕ => factura C (1+i)) :=
    ht.comp_injective (i:=fun i => 1+i) (fun _ _ h => Nat.add_left_cancel h)
  apply summable_of_sum_range_le (c :=
    (∑ x ∈ range (Ritmo.inicio 1), costeQ M.fallaM x) + ∑' i : ℕ, factura C (1+i))
      (coste_positivo M.fallaM)
  intro n
  have hn : n ≤ Ritmo.inicio (1+n) := by
    refine (Nat.le_add_left _ 1).trans ?_
    refine (Nat.lt_two_pow_self).le.trans ?_
    exact (Nat.pow_le_pow_left (by decide : 2≤4) _).trans (Nat.lt_two_pow_self).le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun _ _ _ => coste_positivo _ _)).trans ((hc.bloques n).trans ?_)
  exact add_le_add le_rfl (hs.sum_le_tsum _ (fun i _ =>
    add_nonneg (cuenta_pos _) (mul_nonneg hv (by positivity))))

end Medida

#print axioms Medida.Ensayo.malos
#print axioms Medida.Ensayo.banda
#print axioms Medida.Ensayo.bloques
#print axioms Medida.Ensayo.serie
end
end Baile.Ruta
