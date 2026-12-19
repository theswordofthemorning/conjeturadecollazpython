import Cruce

/-!
  Ley de los mínimos globales de reunión. La etiqueta F se aplica al mínimo,
  no al representante observado. Toda densidad usa inicios de progresiones fijas.
-/
namespace Raices
open Finset Filter Topology CollatzLocal
open IgualdadIdentitaria Auditoria
open scoped Classical

def Color (F : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ m, Minimo m ∧ F m ∧ Identicos x m

theorem unico {x m a : ℕ} (hm : Minimo m) (ha : Minimo a)
    (hx : Identicos x m) (hy : Identicos x a) : m = a :=
  Nat.le_antisymm (hm.2 a ha.1 (identicos_trans (identicos_symm hx) hy))
    (ha.2 m hm.1 (identicos_trans (identicos_symm hy) hx))

theorem color_estable (F : ℕ → Prop) : Estable (Color F) := by
  rintro x y e ⟨m,hm,hf,he⟩
  exact ⟨m,hm,hf,identicos_trans (identicos.mpr e.simetria) he⟩

theorem densidad (F : ℕ → Prop) : ∃ p, Ceiling.CommonDensity (Color F) p := by
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density (M:=0) (F:=Color F)
    (fun x _ => ⟨color_estable F _ _ (un_paso x).simetria,color_estable F _ _ (un_paso x)⟩)
  exact ⟨p,hp⟩

noncomputable def ley (F : ℕ → Prop) := (densidad F).choose

theorem limite (F : ℕ → Prop) : Ceiling.CommonDensity (Color F) (ley F) :=
  (densidad F).choose_spec

theorem determina {P : ℕ → Prop} {p q : ℝ}
    (h : Ceiling.CommonDensity P p) (g : Ceiling.CommonDensity P q) : p = q :=
  tendsto_nhds_unique (h 1 0 (by decide)) (g 1 0 (by decide))

theorem no_neg (F : ℕ → Prop) : 0 ≤ ley F :=
  ge_of_tendsto (limite F 1 0 (by decide)) (Eventually.of_forall fun _ => by positivity)

theorem soporte {F : ℕ → Prop} : 0 < ley F ↔ ∃ m, Minimo m ∧ F m := by
  constructor
  · intro hp
    by_contra! hn
    have vacio : Ceiling.CommonDensity (Color F) 0 := by
      intro u r hu
      have h : ∀ i, ¬ Color F i := by
        rintro _ ⟨m,hm,hf,_⟩
        exact hn _ hm hf
      simp [h]
    exact hp.ne (determina vacio (limite F))
  · rintro ⟨m,hm,hf⟩
    exact masa_positiva (color_estable F) (limite F) hm.1 ⟨m,hm,hf,identicos_refl m⟩

theorem nula {F : ℕ → Prop} : ley F = 0 ↔ ∀ m, Minimo m → ¬ F m := by
  rw [show ley F = 0 ↔ ¬0 < ley F by have := no_neg F; constructor <;> intro h <;> linarith,soporte]
  simp

theorem mon {F G : ℕ → Prop} (h : ∀ m, Minimo m → F m → G m) : ley F ≤ ley G := by
  apply monotonia (limite F) (limite G)
  rintro _ ⟨m,hm,hf,e⟩
  exact ⟨m,hm,h m hm hf,e⟩

theorem misma {F G : ℕ → Prop} (h : ∀ m, Minimo m → (F m ↔ G m)) : ley F = ley G :=
  le_antisymm (mon fun m hm => (h m hm).mp) (mon fun m hm => (h m hm).mpr)

theorem plena {F : ℕ → Prop} (h : ∀ m, Minimo m → F m) : ley F = 1 := by
  have hh : ∀ i, Color F (1*i+1) := by
    intro i
    obtain ⟨m,hm,he,_⟩ := existe (show 0 < 1*i+1 by omega)
    exact ⟨m,hm,h m hm,he⟩
  refine tendsto_nhds_unique (limite F 1 1 (by decide)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  simp only [one_mul] at hh
  simp [hh,hn.ne']

theorem sumar {F G : ℕ → Prop} (h : ∀ m, Minimo m → F m → ¬ G m) :
    ley (fun m => F m ∨ G m) = ley F + ley G := by
  apply determina (limite _)
  intro u r hu
  refine ((limite F u r hu).add (limite G u r hu)).congr' (Eventually.of_forall fun N => ?_)
  have hd : Disjoint ((range N).filter fun i => Color F (u*i+r))
      ((range N).filter fun i => Color G (u*i+r)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨m,hm,hf,he⟩ := (mem_filter.mp hi).2
    obtain ⟨a,ha,hg,hg'⟩ := (mem_filter.mp hi').2
    have eq := unico hm ha he hg'
    exact h _ hm hf (eq.symm ▸ hg)
  have he : (range N).filter (fun i => Color (fun m => F m ∨ G m) (u*i+r)) =
      ((range N).filter fun i => Color F (u*i+r)) ∪
      ((range N).filter fun i => Color G (u*i+r)) := by
    ext i
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hi,m,hm,hf|hg,he⟩
      · exact .inl ⟨hi,m,hm,hf,he⟩
      · exact .inr ⟨hi,m,hm,hg,he⟩
    · rintro (⟨hi,m,hm,hf,he⟩|⟨hi,m,hm,hg,he⟩)
      · exact ⟨hi,m,hm,.inl hf,he⟩
      · exact ⟨hi,m,hm,.inr hg,he⟩
  dsimp only
  rw [he, card_union_of_disjoint hd, Nat.cast_add, add_div]

theorem separar (F G : ℕ → Prop) :
    ley F = ley (fun m => F m ∧ G m) + ley (fun m => F m ∧ ¬ G m) := by
  rw [← sumar (fun m _ hf hg => hg.2 hf.2)]
  apply misma
  intro _ _
  tauto

theorem complemento (F : ℕ → Prop) : ley F + ley (fun m => ¬F m) = 1 := by
  rw [← sumar (fun m _ hf hn => hn hf)]
  exact plena fun _ _ => Classical.em _

noncomputable def atomo (m : ℕ) : ℝ := ley (· = m)

theorem atomo_positivo (m : ℕ) : 0 < atomo m ↔ Minimo m := by
  simp [atomo,soporte]

theorem finita (S : Finset ℕ) :
    ley (fun m => m ∈ S) = ∑ m ∈ S, atomo m := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact nula.mpr fun _ _ => notMem_empty _
  | @insert a S ha ih =>
    rw [sum_insert ha, ← ih, atomo, ← sumar]
    · exact misma fun _ _ => mem_insert
    · rintro x _ rfl
      exact ha

#print axioms limite
#print axioms soporte
#print axioms plena
#print axioms sumar
#print axioms complemento
#print axioms atomo_positivo
#print axioms finita
end Raices
