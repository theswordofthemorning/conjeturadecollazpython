import Primeros
import Level.Descent.Results

/-!
Dos experimentos distintos sobre un padre. Contar primeros índices
da densidad cero. Contar TODA la clase de cada mínimo global que
quedó en el padre da masa positiva ante un solo fallo.
-/
namespace Auditoria
open CollatzLocal CollatzPosDens.Level.FixedTime Finset Filter Topology
open scoped Classical

theorem SeUnen.reflexiva (f : ℕ → ℕ) (x : ℕ) : SeUnen f x x := ⟨0,0,rfl⟩

theorem transporte {f g : ℕ → ℕ} (h : ∀ x, SeUnen g x (f x)) {x y : ℕ}
    (hxy : SeUnen f x y) : SeUnen g x y := by
  have aux : ∀ a z : ℕ, SeUnen g z (f^[a] z) := by
    intro a z
    induction a with
    | zero => exact .reflexiva _ _
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      exact ih.transita (h _)
  obtain ⟨a,b,e⟩ := hxy
  have ha := aux a x
  rw [e] at ha
  exact ha.transita (aux b y).simetria

theorem un_paso (n : ℕ) : SeUnen collatz n (tmap n) := by
  by_cases h : n % 2 = 0
  · exact ⟨1,0,by simp [tmap,collatz,h]⟩
  · have h' : (3*n+1) % 2 = 0 := by omega
    refine ⟨2,0,?_⟩
    change collatz (collatz n) = tmap n
    simp [collatz,tmap,h,h']

theorem mismos_relojes {x y : ℕ} : SeUnen tmap x y ↔ SeUnen collatz x y := by
  refine ⟨transporte un_paso,transporte ?_⟩
  intro n
  by_cases h : n % 2 = 0
  · exact ⟨1,0,by simp [tmap,collatz,h]⟩
  · have h' : (3*n+1) % 2 = 0 := by omega
    exact ⟨1,1,by simp [tmap,collatz,h,h']⟩

def altura (k : ℕ) := 2 ^ (312 * (k+40))

theorem evasion (k X : ℕ) : 2^k * #(evitan collatz (altura k) X) ≤ X := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^40 by decide)
  rw [← mul_assoc, ← pow_add, Nat.add_comm 40]
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (controlled_descent (k+40) X)
  intro x hx
  obtain ⟨hm, hp, h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm,hp,?_⟩
  rintro ⟨t,ht,_⟩
  exact not_lt.mpr (h t) ht

theorem socio_interno {u r : ℕ} (hr : 0 < r) (hu : r < u) :
    Tendsto (fun N : ℕ => ((#{i ∈ range N | Anterior collatz u r i}) : ℝ) / N) atTop (𝓝 1) :=
  densidad_uno evasion hr hu

theorem socio_212383 (N k : ℕ) :
    2^k * #(primeros collatz 589824 212383 N) ≤ 2^k * altura k + 589824*N :=
  cuenta evasion (by decide) (by decide) N k

theorem masa_clase {x : ℕ} (hx : 0 < x) :
    ∃ p : ℝ, Ceiling.CommonDensity (fun n => SeUnen collatz n x) p ∧ 0 < p := by
  obtain ⟨p,h,hp,_⟩ := Descent.meet_above x 0 hx fun _ => Nat.zero_le _
  refine ⟨p,?_,hp⟩
  intro u r hu
  refine (h u r hu).congr' (Eventually.of_forall fun N => ?_)
  congr 3
  apply filter_congr
  intro i _
  exact ⟨fun h => h.2,fun h => ⟨fun _ => Nat.zero_le _,h⟩⟩

theorem monotonia {F G : ℕ → Prop} {p q : ℝ} (hp : Ceiling.CommonDensity F p)
    (hq : Ceiling.CommonDensity G q) (incl : ∀ n, F n → G n) : p ≤ q := by
  refine le_of_tendsto_of_tendsto' (hp 1 0 (by decide)) (hq 1 0 (by decide)) ?_
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,incl _ (mem_filter.mp hi).2⟩

theorem negativa {F : ℕ → Prop} {p : ℝ} (hp : Ceiling.CommonDensity F p) :
    Ceiling.CommonDensity (fun n => ¬ F n) (1-p) := by
  intro u r hu
  refine ((hp u r hu).const_sub (1:ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have h := card_filter_add_card_filter_not (s := range N) (fun i => F (u*i+r))
  rw [card_range] at h
  have e : ((#{i ∈ range N | F (u*i+r)}) : ℝ) +
       #{i ∈ range N | ¬ F (u*i+r)} = N := by exact_mod_cast h
  have ht : (0:ℝ) < N := by exact_mod_cast hn
  rw [eq_div_iff ht.ne', sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
  convert! sub_eq_iff_eq_add'.mpr e.symm using 3
  · congr 1

def Estable (F : ℕ → Prop) := ∀ x y, SeUnen collatz x y → F x → F y

theorem masa_positiva {F : ℕ → Prop} {p : ℝ} (hf : Estable F)
    (hp : Ceiling.CommonDensity F p) {x : ℕ} (hx : 0 < x) (h : F x) : 0 < p := by
  obtain ⟨q,hq,hq'⟩ := masa_clase hx
  exact hq'.trans_le (monotonia hq hp fun _ hy => hf _ _ hy.simetria h)

theorem masa_estable {F : ℕ → Prop} (hf : Estable F) (h1 : ¬ F 1) :
    ∃ p : ℝ, Ceiling.CommonDensity F p ∧ p < 1 ∧
      (0 < p ↔ ∃ x, 0 < x ∧ F x) ∧ (p = 0 ↔ ∀ x, 0 < x → ¬ F x) := by
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density (M := 0) (F := F)
    fun x _ => ⟨hf _ _ (un_paso x).simetria,hf _ _ (un_paso x)⟩
  have hh : Ceiling.CommonDensity F p := hp
  have nc : Estable (fun n => ¬ F n) := fun x y e h h' => h (hf _ _ e.simetria h')
  have no : 0 < 1-p := masa_positiva nc (negativa hh) (by decide : 0 < 1) h1
  have hzero : (∀ x, 0 < x → ¬ F x) → p = 0 := by
    intro h
    have hl := hh 1 1 (by decide)
    have nul : ∀ i : ℕ, ¬ F (1*i+1) := fun _ => h _ (by omega)
    simp only [nul, filter_false, card_empty, Nat.cast_zero, zero_div] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨p,hh,sub_pos.mp no,⟨?_,?_⟩,⟨?_,hzero⟩⟩
  · intro ht
    by_contra he
    exact ht.ne' (hzero fun x hx h => he ⟨x,hx,h⟩)
  · rintro ⟨x,hx,h⟩
    exact masa_positiva hf hh hx h
  · intro he x hx h
    exact (masa_positiva hf hh hx h).ne' he

def Menor (m : ℕ) := ∃ y : ℕ, 0 < y ∧ y < m ∧ SeUnen collatz m y
def Retira (u r : ℕ) := ∀ t : ℕ, Menor (Progresion u r t)
def Marca (u r x : ℕ) := ∃ t : ℕ, ¬ Menor (Progresion u r t) ∧
    SeUnen collatz x (Progresion u r t)

theorem marca_estable (u r : ℕ) : Estable (Marca u r) := by
  rintro x y e ⟨t,h,h'⟩
  exact ⟨t,h,e.simetria.transita h'⟩

theorem base_fuera (u : ℕ) {r : ℕ} (hr : 1 < r) : ¬ Marca u r 1 := by
  rintro ⟨t,h,e⟩
  exact h ⟨1,by decide,by unfold Progresion; omega,e.simetria⟩

theorem retirar_iff (u : ℕ) {r : ℕ} (hr : 1 < r) :
    Retira u r ↔ ∀ x, 0 < x → ¬ Marca u r x := by
  constructor
  · rintro h _ _ ⟨t,hn,_⟩
    exact hn (h t)
  · intro h t
    by_contra hn
    exact h (Progresion u r t) (by unfold Progresion; omega)
      ⟨t,hn,.reflexiva _ _⟩

theorem criterio_padre (u : ℕ) {r : ℕ} (hr : 1 < r) :
    ∃ p : ℝ, Ceiling.CommonDensity (Marca u r) p ∧ p < 1 ∧
      (0 < p ↔ ¬ Retira u r) ∧ (p = 0 ↔ Retira u r) := by
  obtain ⟨p,hp,ht,hpos,hz⟩ := masa_estable (marca_estable u r) (base_fuera u hr)
  refine ⟨p,hp,ht,?_,hz.trans (retirar_iff u hr).symm⟩
  rw [hpos,retirar_iff u hr]
  push Not
  rfl

theorem criterio_212383 :
    ∃ p : ℝ, Ceiling.CommonDensity (Marca 589824 212383) p ∧ p < 1 ∧
      (0 < p ↔ ¬ Retira 589824 212383) ∧ (p = 0 ↔ Retira 589824 212383) :=
  criterio_padre _ (by decide)

#print axioms mismos_relojes
#print axioms socio_interno
#print axioms socio_212383
#print axioms masa_clase
#print axioms masa_estable
#print axioms criterio_padre
#print axioms criterio_212383
end Auditoria
