import CodexBLlegadaAcotada
import Mathlib.Order.Filter.AtTopBot.Basic

/- Codex B · Precisión simultánea en dos y tres.
   El incremento es siempre positivo. Un umbral vale para todos los
   múltiplos, sin densidad ni descarte de excepciones. -/
namespace CodexBEntorno
open Filter
variable {a b d i j k x : ℕ} {P Q : ℕ → Prop}

def cerca : Filter ℕ where
  sets := {S | ∃ k : ℕ, ∀ d : ℕ, 0<d → 6^k∣d → d∈S}
  univ_sets := ⟨0,fun _ _ _=>Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨k,h⟩ t
    exact ⟨k,fun d p w=>t (h d p w)⟩
  inter_sets := by
    rintro _ _ ⟨i,h⟩ ⟨j,g⟩
    exact ⟨i+j,fun d p w=>⟨h d p (dvd_trans (pow_dvd_pow 6 (by omega : i≤i+j)) w),
      g d p (dvd_trans (pow_dvd_pow 6 (by omega : j≤i+j)) w)⟩⟩

theorem entorno : (∀ᶠ d in cerca, P d) ↔ ∃ k : ℕ, ∀ d, 0<d → 6^k∣d → P d := Iff.rfl

instance : cerca.NeBot := by
  constructor
  intro h
  have v : ∀ᶠ _d in cerca, False := by rw [h];simp
  obtain ⟨k,g⟩ := entorno.mp v
  exact g (6^k) (by positivity) (dvd_refl _)

theorem todas (h : ∀ᶠ d in cerca, P d) :
    ∃ k : ℕ, ∀ i j t : ℕ, k≤i → k≤j → 0<t → P (2^i*3^j*t) := by
  obtain ⟨k,f⟩ := entorno.mp h
  refine ⟨k,fun i j t l r p=>f _ (by positivity) ?_⟩
  rw [show 6=(2:ℕ)*3 by decide,mul_pow]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (pow_dvd_pow _ l) (pow_dvd_pow _ r)) t

theorem finitos (k : ℕ) {R : ℕ → ℕ → Prop} (h : ∀ i<k, ∀ᶠ d in cerca, R i d) :
    ∀ᶠ d in cerca, ∀ i<k, R i d := by
  induction k with
  | zero => exact Eventually.of_forall (by simp)
  | succ k ih =>
    refine ((ih (fun i p=>h i (by omega))).and (h k (by omega))).mono ?_
    rintro d ⟨s,t⟩ i l
    rcases Nat.lt_or_eq_of_le (by omega : i≤k) with v|rfl
    · exact s i v
    · exact t

theorem alto (k : ℕ) : ∀ᶠ d in cerca, k<d := by
  exact entorno.mpr ⟨k,fun d p w=>(Nat.lt_pow_self (by decide : 1<6)).trans_le
    (Nat.le_of_dvd p w)⟩

theorem precision (k : ℕ) : ∀ᶠ d in cerca, 6^k∣d :=
  entorno.mpr ⟨k,fun _ _ w=>w⟩

def Suave (a : ℕ) := ∃ k : ℕ, a∣6^k

theorem Suave.prod (s : Suave a) (t : Suave b) : Suave (a*b) := by
  obtain ⟨i,h⟩ := s
  obtain ⟨j,g⟩ := t
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul h g⟩

theorem Suave.pos (s : Suave a) : 0<a := by
  obtain ⟨i,h⟩ := s
  exact Nat.pos_of_dvd_of_pos h (by positivity)

theorem Suave.divide (s : Suave a) : ∀ᶠ d in cerca, a∣d := by
  obtain ⟨i,h⟩ := s
  exact (precision i).mono (fun _ e=>dvd_trans h e)

theorem dos (i : ℕ) : Suave (2^i) := ⟨i,pow_dvd_pow_of_dvd (by decide) i⟩
theorem tres (i : ℕ) : Suave (3^i) := ⟨i,pow_dvd_pow_of_dvd (by decide) i⟩
theorem uno : Suave 1 := ⟨0,one_dvd _⟩
theorem seis (i : ℕ) : Suave (6^i) := ⟨i,dvd_refl _⟩

theorem cociente (s : Suave a) : Tendsto (fun d=>d/a) cerca cerca := by
  apply tendsto_def.mpr
  rintro S ⟨i,h⟩
  change ∀ᶠ d in cerca, d/a∈S
  refine (((s.prod (seis i)).divide).and (alto 0)).mono ?_
  rintro d ⟨w,l⟩
  have m := Nat.mul_div_cancel' (dvd_trans (dvd_mul_right a _) w)
  exact h _ (Nat.pos_of_mul_pos_left (m.symm ▸ l : 0<a*(d/a)))
    (Nat.dvd_of_mul_dvd_mul_left s.pos (by rw [m];exact w))

end CodexBEntorno

#print axioms CodexBEntorno.todas
#print axioms CodexBEntorno.finitos
#print axioms CodexBEntorno.cociente
