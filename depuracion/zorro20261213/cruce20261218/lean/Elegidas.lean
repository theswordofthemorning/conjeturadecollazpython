import PasoVariable

/-!
  Densidad común para cualquier selector, incluso dependiente de
  toda la muestra. Se cubren los sucesos estables desde un umbral.
-/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}
variable {A : ℕ → ℕ} {R : ℕ → ℕ → ℕ}

def tasaElegida (A : ℕ → ℕ) (R : ℕ → ℕ → ℕ) (V : ℕ → Prop) (N : ℕ) :=
  proportion (muestra (A N) (R N) V) N

def Uniforme (F : ℕ → Prop) (p : ℝ) :=
  ∀ ⦃A⦄, Ligera A → ∀ ⦃R⦄, Elige A R → Tendsto (tasaElegida A R F) atTop (𝓝 p)

theorem inferior (hc : 1≤C) (h : Salta C U V)
    (hu : Tendsto (proportion U) atTop (𝓝 p)) (ha : Ligera A) (hr : Elige A R) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop, p-ε < tasaElegida A R V N := by
  have hx : Tendsto (fun N => A N*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left _ (ha.1 N)) tendsto_id
  have ht := (hu.comp hx).sub (gratis hc ha)
  rw [sub_zero] at ht
  intro ε he
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self p he)),
    eventually_gt_atTop (0:ℕ)] with N hn hp
  apply lt_of_lt_of_le hn
  exact sub_le_iff_le_add.mpr (tarifa h (hr N) hc (cabe C hp))

theorem llena (hc : 1≤C) (h : Salta C U V)
    (hu : Tendsto (proportion U) atTop (𝓝 1)) : Uniforme V 1 := by
  intro A ha R hr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [inferior hc h hu ha hr ε he,eventually_gt_atTop (0:ℕ)] with N hn hp
  have hs : tasaElegida A R V N ≤ 1 := by
    unfold tasaElegida proportion
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range N)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem salta {m : ℕ} (h : After m F) : Salta (m+1) F F := by
  intro x y k hx hxy hy e
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have hh : y-x=0 := (congrArg Prod.snd e.symm : _)
    rw [show y=x by omega]; exact id
  have ht : m*2^k ≤ x := by
    refine le_trans ?_ hx
    rw [Nat.add_mul,one_mul,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hk)))
  have hv := Franja.transmite h ht e
  rw [levanta,levanta,add_zero,Nat.add_sub_of_le hxy] at hv
  exact hv.mp

theorem habitual (h : Ceiling.CommonDensity F p) :
    Tendsto (proportion F) atTop (𝓝 p) := by
  unfold proportion
  simpa only [one_mul,add_zero] using! h 1 0 (by decide)

theorem complemento (F : ℕ → Prop) (hp : 0<N) :
    proportion (fun x => ¬F x) N = 1 - proportion F N := by
  have h := card_filter_add_card_filter_not (s:=range N) (fun x => F x)
  rw [card_range] at h
  rw [eq_sub_iff_add_eq,proportion,proportion,←add_div,←Nat.cast_add,add_comm]
  refine Eq.trans (b:= (N:ℝ) / N) ?_ (div_self (by positivity))
  congr 2
  convert! h using 1
  exact congrArg₂ (·+·) rfl (congrArg card (by ext x; simp))

theorem todas {m : ℕ} (h : After m F) (hf : Ceiling.CommonDensity F p) :
    Uniforme F p := by
  have hg : After m (fun x => ¬F x) := fun x hx => not_congr (h x hx)
  intro A ha R hr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [inferior (by omega) (salta h) (habitual hf) ha hr ε he,
    inferior (by omega) (salta hg) (habitual (negativa hf)) ha hr ε he,
    eventually_gt_atTop (0:ℕ)] with N hv hu hn
  change 1-p-ε < proportion (fun i => ¬muestra (A N) (R N) F i) N at hu
  rw [complemento _ hn] at hu
  rw [Real.dist_eq,abs_lt]
  unfold tasaElegida at *
  constructor <;> linarith

end
#print axioms inferior
#print axioms llena
#print axioms salta
#print axioms todas
end Seleccion
