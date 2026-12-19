import FueraDeDos
import Level.Descent.Coupling.Bounds

/-!
  Aplicación probabilística del empaquetado de R. Banthia. Mientras la
  lista conserve muchos estados se paga con masa. Una vez reducido el
  número de estados ya no puede crecer.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {d : ℕ}

structure Altas (N k : ℕ) (A : SetP) (x : ℝ) : Prop where
  valida : Valid A x
  techo : ∀ p ∈ A, p.1+k<N

theorem Altas.avanza (h : Altas N (k+1) A x) (b : ℕ) :
    Altas N k (push A b) (root x b) := by
  refine ⟨valid_push h.valida b,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  rw [adv_level]
  have := h.techo p hp
  omega

theorem Altas.niveles (h : Altas N k A x) : Levels A N :=
  fun p hp => by have := h.techo p hp; omega

theorem Altas.cuenta (h : Altas N k A x) :
    (A.card:ℝ) ≤ mass A x/1024 + 2^21*(N:ℝ) := by
  rcases Nat.eq_zero_or_pos N with e|e
  · have he : A=∅ := eq_empty_of_forall_notMem fun p hp => by have := h.techo p hp; omega
    rw [he]
    simp [mass]
  have hm : Levels A (N-1) := fun p hp => by have := h.techo p hp; omega
  have ha := packing h.valida hm
  rwa [Nat.sub_add_cancel e] at ha

def pesada (N : ℕ) (A : SetP) (x : ℝ) :=
  if A.card ≤ 2^22*N then (0:ℝ) else mass A x

theorem pesada_le (N : ℕ) (A : SetP) (x : ℝ) :
    0 ≤ pesada N A x ∧ pesada N A x ≤ mass A x := by
  unfold pesada
  have := masa_pos A x
  split <;> constructor <;> linarith

theorem contraccion (h : Altas N k A x) :
    (mass (push A 0) (root x 0)+mass (push A 1) (root x 1))/2 ≤
      0.98*mass A x + 2^21*(N:ℝ) ∧
    (pesada N (push A 0) (root x 0)+pesada N (push A 1) (root x 1))/2 ≤
      0.98*pesada N A x := by
  have h1 := mass_fair h.valida
  have h2 := h.cuenta
  have h3 := masa_pos A x
  constructor
  · linarith only [h1,h2,h3]
  by_cases he : A.card ≤ 2^22*N
  · have hu (b : ℕ) : (push A b).card ≤ 2^22*N := (push_card A b).trans he
    simp only [pesada,ite_eq_left he,ite_eq_left (hu 0),ite_eq_left (hu 1)]
    norm_num
  have he' : (2:ℝ)^22*N < A.card := by exact_mod_cast not_le.mp he
  have hm (b : ℕ) := (pesada_le N (push A b) (root x b)).2
  conv_rhs => rw [pesada,ite_eq_right he]
  linarith only [h1,h2,h3,he',hm 0,hm 1]

theorem demasiadas (h : Altas N k A x) (he : ¬ A.card ≤ 2^22*N) :
    1 ≤ pesada N A x := by
  have h1 : (2:ℝ)^22*N+1 ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp he)
  rw [pesada,ite_eq_right he]
  linarith only [h1,h.cuenta,Nat.cast_nonneg (α:=ℝ) N]

def ingreso (N k : ℕ) := 50*2^21*(N:ℝ)*(1-0.98^k)

theorem ingreso_paso (N k : ℕ) :
    ingreso N (k+1) = ingreso N k + 0.98^k*(2^21*(N:ℝ)) := by
  unfold ingreso
  rw [pow_succ]
  ring

theorem propaga {u w z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (h : ∀ {A x}, Altas N 0 A x → mu d A j ≤ u*pesada N A x+w+z*mass A x)
    (he : Altas N k A x) :
    mu d A (k+j) ≤ u*0.98^k*pesada N A x+w+z*(0.98^k*mass A x+ingreso N k) := by
  induction k generalizing A x with
  | zero => simpa [ingreso] using h he
  | succ k ih =>
    have ha := add_le_add (ih (he.avanza 0)) (ih (he.avanza 1))
    obtain ⟨h1,h2⟩ := contraccion he
    have hb := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ z*0.98^k)
    have hc := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ u*0.98^k)
    rw [←paso] at ha
    rw [Nat.succ_add,ingreso_paso,pow_succ]
    linarith only [ha,hb,hc]

theorem recorta {u w z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (h : ∀ {A x}, Altas N 0 A x → mu d A j ≤ u*pesada N A x+w+z*mass A x)
    (he : Altas N k A x) :
    mu d A (k+j) ≤ u*(0.98^k*mass A x)+w+z*(0.98^k*mass A x+50*2^21*(N:ℝ)) := by
  have hl : ingreso N k ≤ 50*2^21*(N:ℝ) := by
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  refine (propaga hu hz h he).trans ?_
  rw [mul_assoc u]
  have := (pesada_le N A x).2
  gcongr

end
#print axioms Altas.cuenta
#print axioms contraccion
#print axioms demasiadas
#print axioms propaga
#print axioms recorta
end Listas
