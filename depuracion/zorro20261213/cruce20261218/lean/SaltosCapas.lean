import PrecioCapas

/-!
  Cuando el número de niveles crece hay que distinguir la pérdida del
  color de la simple ampliación de la lista. En cada escala h sólo puede
  haber una octava de ese tipo. Se cobra el cambio en la lista doble.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango
variable {S : Finset ℕ} {G : ℕ → Prop}

def sube (F : ℕ → Prop) (u : ℕ) :=
  2 ≤ ℓ u ∧ Listas.escala (ℓ u) ≠ Listas.escala (ℓ u+1) ∧ cambia F u

theorem una_octava (hk : 2≤k) (he : Listas.escala k ≠ Listas.escala (k+1)) :
    k+1 = Listas.lado (Listas.escala k+1) := by
  have hh := Listas.superior k
  have hs := Listas.inferior k (by omega)
  by_contra! e
  exact he (Listas.identifica (mem_Ico.mpr ⟨by omega,by omega⟩)).symm

theorem coste_octava (hf : After m F) (hk : 2≤k)
    (hs : ∀ u ∈ S, ℓ u=k ∧ cambia F u) :
    harm S ≤ 2*precio m*(1/2)^Listas.escala k := by
  have hu : S ⊆ range (2^(k+1)) := by
    intro u h
    rw [mem_range,←(hs _ h).1]
    exact Nat.lt_pow_succ_log_self (by decide) u
  have h1 : harm S ≤ (∑ u ∈ S, luz (cambia F) u)/(2:ℝ)^k := by
    rw [sum_div]
    refine sum_le_sum fun u h => ?_
    obtain ⟨h0,hc⟩ := hs u h
    have hh : 0<u := by
      by_contra! ht
      simp [show u=0 by omega,Ritmo.rango] at h0
      omega
    rw [luz,ite_eq_left hc]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (rank_bounds hh h0).1)
  have h2 : ∑ u ∈ S, luz (cambia F) u ≤ acum (luz (cambia F)) (2^(k+1)) :=
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by unfold luz;split <;> norm_num)
  refine h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans ?_)
  have ht := prefijo hf hk
  rw [Listas.tam,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) k] at ht
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem saltos (hf : After m F) : Summable (costeQ (sube F)) := by
  let P := fun h u => sube F u ∧ Listas.escala (ℓ u)=h
  have hc := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_left (2*precio m)
  have hu := precio_pos m
  refine suma_subconjunto (fun u (h : sube F u) => ⟨_,h,rfl⟩)
    (Escalas.union_armonica (P:=P) hc (fun _ => by positivity) ?_)
  intro i S hs
  rcases S.eq_empty_or_nonempty with e|e
  · rw [e,harm,sum_empty]; positivity
  obtain ⟨u,h⟩ := e
  obtain ⟨⟨hk,h0,_⟩,hi⟩ := hs u h
  rw [←hi]
  refine coste_octava hf hk ?_
  intro v hv
  obtain ⟨⟨hk',h0',he⟩,hi'⟩ := hs v hv
  have hh := una_octava hk h0
  have hg := una_octava hk' h0'
  rw [hi] at hh
  rw [hi'] at hg
  exact ⟨by omega,he⟩

theorem extiende (hf : After m F) (hp : Ceiling.CommonDensity F δ)
    (hg : ∀ u, G u → F u) (hh : ∀ u, F u → ¬ G u → cambia F u) :
    Tendsto (fun n : ℕ => acum (luz G) n / n) atTop (𝓝 δ) := by
  have h1 : Tendsto (fun n : ℕ => acum (luz F) n / n) atTop (𝓝 δ) := by
    refine (hp 1 0 (by decide)).congr' (Eventually.of_forall fun n => ?_)
    simp [acum,luz]
  have h2 : Sublinear (fun n => acum (luz F) n - acum (luz G) n) := by
    apply (escasa hf).of_le
    intro n
    unfold acum
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro u _
    by_cases h : F u
    · by_cases ha : G u
      · simp only [luz,h,ha,ite_true,sub_self,abs_zero];split <;> norm_num
      simp [luz,h,ha,hh _ h ha]
    have ha : ¬G u := fun e => h (hg _ e)
    simp only [luz,h,ha,ite_false,sub_self,abs_zero]
    split <;> norm_num
  simpa only [sub_div,sub_zero,sub_sub_cancel] using h1.sub h2.ratio

end
#print axioms una_octava
#print axioms coste_octava
#print axioms saltos
#print axioms extiende
end CapasAltas
