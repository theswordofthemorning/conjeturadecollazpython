import MaximoPerdida
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/- Se lee el exponente desde su extremo menos significativo,
   elevando la base al cuadrado y redondeando en cada producto. -/
namespace PotenciaDirigida
noncomputable section
def unidad : ℕ := 1000000000000000
def valor (a : ℕ) : ℝ := (a:ℝ) / unidad

def producto (r a b : ℕ) := a*b/unidad+r

def pot (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => unidad
  | f+1,a,n =>
    let u := pot r f (producto r a a) (n/2)
    if n%2=0 then u else producto r a u

theorem pos : 0 < (unidad:ℝ) := by norm_num [unidad]
theorem basal (a : ℕ) : 0 ≤ valor a := div_nonneg (Nat.cast_nonneg _) pos.le
theorem uno : valor unidad = 1 := div_self pos.ne'
theorem orden {a b : ℕ} (h : a≤b) : valor a ≤ valor b :=
  (div_le_div_iff_of_pos_right pos).mpr (by exact_mod_cast h)

theorem abajo (a b : ℕ) :
    valor (producto 0 a b) ≤ valor a * valor b := by
  have e : (↑(a*b/unidad) : ℝ)*unidad ≤ (a:ℝ)*b := by exact_mod_cast Nat.div_mul_le_self (a*b) unidad
  have u := pos
  simp only [producto,add_zero,valor]
  rw [div_mul_div_comm,div_le_div_iff₀ u (mul_pos u u)]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right e u.le

theorem arriba (a b : ℕ) :
    valor a * valor b ≤ valor (producto 1 a b) := by
  have e : (a:ℝ)*b ≤ (↑(a*b/unidad)+1 : ℝ)*unidad := by
    have d := Nat.lt_div_mul_add (a:=a*b) (show 0<unidad by decide)
    exact_mod_cast (show a*b≤(a*b/unidad+1)*unidad by rw [add_mul,one_mul];omega)
  have u := pos
  simp only [producto,valor,Nat.cast_add,Nat.cast_one]
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos u u) u,←mul_assoc]
  exact mul_le_mul_of_nonneg_right e u.le

theorem intervalos (f n a b : ℕ) (l : n<2^f) {x : ℝ} (u : valor a ≤ x) (v : x ≤ valor b) :
    valor (pot 0 f a n) ≤ x^n ∧ x^n ≤ valor (pot 1 f b n) := by
  induction f generalizing n a b x with
  | zero =>
    have d : n=0 := by rw [pow_zero] at l; omega
    simp [pot,uno,d]
  | succ f ih =>
    rw [pow_succ] at l
    have p := (basal _).trans u
    obtain ⟨e,g⟩ := ih (n/2) (producto 0 a a) (producto 1 b b) (by omega)
      (x:=x*x) ((abajo a a).trans (mul_self_le_mul_self (basal a) u))
      ((mul_self_le_mul_self p v).trans (arriba b b))
    have eq : x^n = if n%2=0 then (x*x)^(n/2) else x*(x*x)^(n/2) := by
      rw [←sq,←pow_mul]
      split
      · exact congrArg (x^·) (show n=2*(n/2) by omega)
      · rw [←pow_succ']
        exact congrArg (x^·) (show n=2*(n/2)+1 by omega)
    rw [pot,pot,eq]
    by_cases h : n%2=0
    · simpa only [h,↓reduceIte] using And.intro e g
    · simp only [h,↓reduceIte]
      exact ⟨(abajo _ _).trans (mul_le_mul u e (basal _) p),
        (mul_le_mul v g (le_trans (basal _) e) (basal _)).trans (arriba _ _)⟩

theorem cotas (a n : ℕ) (h : n<2^21) :
    valor (pot 0 21 a n) ≤ valor a ^ n ∧ valor a ^ n ≤ valor (pot 1 21 a n) :=
  intervalos _ n _ _ h le_rfl le_rfl

def inferior2 := 1000000693147418
def superior2 := 1000000693147422
def inferior3 := 1000001098612890

def raiz (x : ℝ) := x^((1000000:ℝ)⁻¹)

theorem pot_raiz {x : ℝ} (h : 0≤x) : raiz x ^ 1000000 = x := by
  simpa only [raiz,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow h (n:=1000000) (by decide)

theorem dos : valor inferior2 ≤ raiz 2 ∧ raiz 2 ≤ valor superior2 := by
  have p : 0≤raiz 2 := by unfold raiz; positivity
  have e := pot_raiz (by norm_num : (0:ℝ)≤2)
  constructor
  · apply (pow_le_pow_iff_left₀ (basal _) p (show 1000000≠0 by decide)).mp
    rw [e]
    apply (cotas _ _ (by decide)).2.trans
    have z := orden (show pot 1 21 inferior2 1000000 ≤ 2*unidad by decide +kernel)
    norm_num [valor,unidad] at z ⊢
    exact z
  · apply (pow_le_pow_iff_left₀ p (basal _) (show 1000000≠0 by decide)).mp
    rw [e]
    apply le_trans _ (cotas _ _ (by decide)).1
    have z := orden (show 2*unidad ≤ pot 0 21 superior2 1000000 by decide +kernel)
    norm_num [valor,unidad] at z ⊢
    exact z

theorem tres : valor inferior3 ≤ raiz 3 := by
  have p : 0≤raiz 3 := by unfold raiz; positivity
  apply (pow_le_pow_iff_left₀ (basal _) p (show 1000000≠0 by decide)).mp
  rw [pot_raiz (by norm_num : (0:ℝ)≤3)]
  apply (cotas _ _ (by decide)).2.trans
  have z := orden (show pot 1 21 inferior3 1000000 ≤ 3*unidad by decide +kernel)
  norm_num [valor,unidad] at z ⊢
  exact z

end
end PotenciaDirigida

#print axioms PotenciaDirigida.intervalos
#print axioms PotenciaDirigida.dos
#print axioms PotenciaDirigida.tres
