import LeeLey
import Relojes

/-!
  Variación total de la respuesta. La pregunta sobre el mínimo puede
  escogerse incluso después de mirar la muestra. La progresión es fija.
-/
namespace Lector
open Finset Filter Topology CollatzLocal CollatzLocal.Power
open Raices
open scoped Classical

noncomputable def frecuencia (f : ℕ → ℕ) (u r n : ℕ) (F : ℕ → Prop) :=
  proportion (fun i => F (f (u*i+r))) n

noncomputable def distribucion (f : ℕ → ℕ → ℕ) (n : ℕ) (F : ℕ → Prop) :=
  proportion (fun i => F (f n i)) n

noncomputable def medida {α : Type} (N : α → ℕ) (f : α → ℕ → ℕ) (n : α) (F : ℕ → Prop) :=
  proportion (fun i => F (f n i)) (N n)

theorem variacion {α : Type} {l : Filter α} {N : α → ℕ} {f : α → ℕ → ℕ}
    (h : ∀ F : ℕ → Prop, Tendsto (fun n => medida N f n F) l (𝓝 (ley F)))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in l, ∀ F : ℕ → Prop, |medida N f n F - ley F| < ε := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(ε/4)) (by norm_num : (1:ℝ)<2)
  have ht : 1/(2:ℝ)^k < ε/4 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity : 0<ε/4)).mp hk
  let H := Auditoria.altura k
  let T := (range H).powerset
  have corte (F : ℕ → Prop) :
      ∀ᶠ n in l, |medida N f n F - ley F| < ε/4 := by
    have g : Tendsto (fun n => medida N f n F) l (𝓝 (ley F)) := h F
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp g (ε/4) (by positivity)
  have finitos (S : Finset (Finset ℕ)) :
      ∀ᶠ n in l, ∀ A ∈ S, |medida N f n (· ∈ A) - ley (· ∈ A)| < ε/4 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert A S _ ih =>
      filter_upwards [corte (· ∈ A),ih] with n ha hs
      intro B hB
      rcases mem_insert.mp hB with e|e
      · rwa [e]
      exact hs B e
  filter_upwards [finitos T,corte (fun y => ¬y<H)] with n hs ho
  intro F
  let A := (range H).filter F
  have ha := hs A (mem_powerset.mpr (filter_subset _ _))
  have hl : ley (· ∈ A) = ley (fun y => F y ∧ y<H) :=
    misma fun y _ => by rw [show A=(range H).filter F from rfl,mem_filter,mem_range,and_comm]
  have hq : ley (fun y => ¬y<H) ≤ 1/(2:ℝ)^k := by
    simpa only [H,not_lt] using cola_masa k
  have hz := error_corte F (show Auditoria.altura k ≤ H by exact le_rfl)
  have he' : |medida N f n F - medida N f n (· ∈ A)| ≤
      medida N f n (fun y => ¬y<H) := by
    simpa only [medida,one_mul,add_zero] using! cerca
      (R:=fun x => f n x < H) (P:=fun x => F (f n x)) (Q:=fun x => f n x ∈ A)
      (fun x hx => by simp [A,hx]) 1 0 (N n)
  rw [hl] at ha
  rw [abs_sub_lt_iff] at ha ho ⊢
  rw [abs_sub_le_iff] at he'
  constructor <;> linarith only [ht,hq,hz.1,hz.2,ha.1,ha.2,ho.1,he'.1,he'.2]

theorem total {f : ℕ → ℕ → ℕ}
    (h : ∀ F : ℕ → Prop, Tendsto (fun n => distribucion f n F) atTop (𝓝 (ley F)))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ F : ℕ → Prop, |distribucion f n F - ley F| < ε := by
  exact variacion (N:=id) (f:=f) h he

theorem simultanea {f : ℕ → ℕ}
    (h : ∀ F : ℕ → Prop, Ceiling.CommonDensity (fun x => F (f x)) (ley F))
    (u r : ℕ) (hu : 0<u) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ F : ℕ → Prop, |frecuencia f u r n F - ley F| < ε := by
  exact total (f:=fun _ i => f (u*i+r)) (fun F => h F u r hu) he

theorem medir (a b d : ℕ → ℕ) (ha : Superior a) (hb : Tendsto b atTop atTop)
    (hd : Tendsto d atTop atTop) (u r : ℕ) (hu : 0<u) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∀ F : ℕ → Prop,
      |frecuencia (respuesta a b d) u r n F - ley F| < ε :=
  simultanea (ley_visible ha hb hd) u r hu he

theorem enteros (u r : ℕ) (hu : 0<u) {ε : ℝ} (he : 0<ε) :
    Ceiling.CommonDensity (fun x => respuesta breve doble doble x = 0) 1 ∧
    ∀ᶠ n in atTop, ∀ F : ℕ → Prop,
      |frecuencia (respuesta largo doble doble) u r n F - ley F| < ε :=
  ⟨abajo antes,medir _ _ _ basta crece_doble crece_doble u r hu he⟩

#print axioms variacion
#print axioms total
#print axioms simultanea
#print axioms medir
#print axioms enteros
end Lector
