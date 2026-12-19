import EscalaInversa

/-!
  Con el peso de NewTree la rama principal conserva al menos 1/220
  de la masa. La prueba sólo emplea enteros en la comparación de los
  exponentes de la masa y el tamaño.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}

def Etiquetas (v : ℕ → ℕ) := RowTable v ∧
    (∀ x, x%3=2 → 0 < raw v x) ∧ ∀ x, raw v x ≤ 2^27

theorem divide (hv : RowTable v) (hx : x%3=2) (h : Carga v x m A) :
    Carga v (4*x) m (avanza 0 2 A) ∨
    ∃ y e q, y%3=2 ∧ Rama x y 1 e ∧ 1/220 ≤ q ∧ q<1 ∧
      Carga v (4*x) (m*q) (avanza 0 2 A) ∧ Carga v y (m*(1-q)) (avanza 1 e A) := by
  let W := 268435456 * (raw v x:ℝ)
  let P := 76917044 * (raw v (4*x):ℝ)
  have hp : 0<(raw v x:ℝ) := by exact_mod_cast h.positiva
  have hw : 0<W := by unfold W; positivity
  rcases le_or_gt W P with hle|hlt
  · have hc := h.asigna (y:=4*x) (q:=1) one_pos le_rfl doble (by rw [mul_one]; exact hle)
    rw [mul_one] at hc
    exact .inl hc
  rcases hijos hv hx with he|⟨he,y,e,b,hy,hr,hb,ht⟩
  · exact (hlt.not_ge (by unfold P W;exact_mod_cast he)).elim
  have he' : W ≤ 220*P := by unfold W P;exact_mod_cast he
  have ht' : W ≤ P+b*(raw v y:ℝ) := by unfold W P;exact_mod_cast ht
  have hq : 1/220 ≤ P/W := (le_div_iff₀ hw).mpr (by linarith only [he'])
  have hl := (div_lt_one hw).mpr hlt
  have ha : W*(P/W) = P := mul_div_cancel₀ P hw.ne'
  refine .inr ⟨y,e,P/W,hy,hr,hq,hl,h.asigna (by linarith only [hq]) hl.le doble ha.le,?_⟩
  refine h.asigna (sub_pos.mpr hl) (by linarith only [hq]) hb ?_
  change W*(1-P/W) ≤ _
  rw [mul_sub,mul_one,ha]
  linarith only [ht']

private theorem transfiere {X Z T : ℝ} {p l : ℕ} (ht : 0<T)
    (ha : 0<A) (hz : 0<Z)
    (h : m^p*A^l ≤ X^p) (hc : 1≤T*m) (hu : (T*X)^p ≤ Z^l) (hl : l≠0) : A ≤ Z := by
  apply le_of_pow_le_pow_left₀ hl hz.le
  calc
    _ ≤ (T*m)^p * A^l := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc)
    _ = T^p * (m^p * A^l) := by rw [mul_pow,mul_assoc]
    _ ≤ T^p * X^p := by gcongr
    _ = (T*X)^p := (mul_pow _ _ _).symm
    _ ≤ _ := hu

theorem acotada (hv : Etiquetas v) (hc : Carga v x m A)
    (hm : 1≤(2:ℝ)^K*m) (hh : (K+27)*1250 ≤ H*1127) : A ≤ 2^H := by
  refine transfiere (by positivity) (zero_lt_one.trans_le hc.grande)
    (by positivity) hc.peso hm ?_ (by decide)
  have ht : (raw v x:ℝ) ≤ 2^27 := by exact_mod_cast hv.2.2 x
  calc
    _ ≤ ((2:ℝ)^K * 2^27)^1250 := by gcongr
    _ = (2:ℝ)^((K+27)*1250) := by rw [← pow_add,← pow_mul]
    _ ≤ (2:ℝ)^(H*1127) := pow_le_pow_right₀ (by norm_num) hh
    _ = _ := pow_mul _ H _

#print axioms divide
#print axioms acotada
end
end Ratón.Tronco
