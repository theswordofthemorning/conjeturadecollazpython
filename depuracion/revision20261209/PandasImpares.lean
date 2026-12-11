import Pandas

/- Cotas racionales para los dos tramos del residuo de primera llegada. -/
namespace PandasImpares

def producto (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => producto f m * f m

def factor (x : ℚ) : ℚ := 1 + 1 / (3 * x)

theorem paso {j x : ℚ} (hj : 1 ≤ j) (hx : 2*j+1 ≤ x) :
    j * (factor x)^6 ≤ j + 1 := by
  have hj' : 0 < 6*j+3 := by linarith
  have hx' : 0 < 3*x := by linarith
  have hfac : factor x ≤ (6*j+4)/(6*j+3) := by
    rw [factor, show 1 + 1 / (3*x) = (3*x+1)/(3*x) by
      rw [add_div, div_self (ne_of_gt hx')]]
    apply (div_le_div_iff₀ hx' hj').2
    nlinarith
  have hpos : 0 ≤ factor x := by unfold factor; positivity
  have hnum : j*(6*j+4)^6 ≤ (j+1)*(6*j+3)^6 := by
    have e : (j+1)*(6*j+3)^6 - j*(6*j+4)^6 =
        729 + 5381*j + 15624*j^2 + 22140*j^3 + 15120*j^4 + 3888*j^5 := by ring
    have : 0 ≤ 729 + 5381*j + 15624*j^2 + 22140*j^3 + 15120*j^4 + 3888*j^5 := by
      positivity
    linarith
  calc
    j*(factor x)^6 ≤ j*((6*j+4)/(6*j+3))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hfac 6) (by linarith)
    _ ≤ j + 1 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hj' 6)]
      exact hnum

/-- El índice i empieza en cero. La hipótesis es la cota por rango de los impares ordenados. -/
theorem cola (x : ℕ → ℚ) (m : ℕ) (hr : ∀ i < m, 2*(i : ℚ)+3 ≤ x i) :
    (producto (fun i => factor (x i)) m)^6 ≤ (m : ℚ)+1 := by
  induction m with
  | zero => norm_num [producto]
  | succ m ih =>
    have anterior := ih (fun i hi => hr i (by omega))
    have localiza := hr m (by omega)
    have p := paso (j := (m : ℚ)+1) (x := x m) (by have := Nat.cast_nonneg (α := ℚ) m; linarith)
      (by linarith)
    simp only [producto, mul_pow, Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right anterior (by positivity)).trans p

def masa : List ℚ → ℚ
  | [] => 0
  | a :: l => a + masa l

def correccion : List ℚ → ℚ
  | [] => 1
  | a :: l => (1+a) * correccion l

theorem prefijo (l : List ℚ) (hn : ∀ a ∈ l, 0 ≤ a) (hs : masa l < 1) :
    0 ≤ masa l ∧ 0 ≤ correccion l ∧ correccion l * (1-masa l) ≤ 1 := by
  induction l with
  | nil => norm_num [masa, correccion]
  | cons a l ih =>
    have ha := hn a (by simp)
    change a + masa l < 1 at hs
    obtain ⟨hm, hc, h⟩ := ih (fun b hb => hn b (by simp [hb])) (by linarith)
    refine ⟨by change 0 ≤ a + masa l; linarith,
      by change 0 ≤ (1+a)*correccion l; positivity, ?_⟩
    have paso_alto : (1+a)*(1-(a+masa l)) ≤ 1-masa l := by
      nlinarith [mul_nonneg ha hm, sq_nonneg a]
    calc
      correccion (a :: l) * (1-masa (a :: l)) =
          correccion l * ((1+a)*(1-(a+masa l))) := by simp [correccion, masa]; ring
      _ ≤ correccion l * (1-masa l) := mul_le_mul_of_nonneg_left paso_alto hc
      _ ≤ 1 := h

theorem presupuesto {p r : ℚ} {m : ℕ}
    (hp : 0 ≤ p) (halto : p ≤ 50/47)
    (hcola : r^6 ≤ (m : ℚ)+1) (hm : m ≤ 2824) : p*r < 4 := by
  have h6 : (p*r)^6 < 4^6 := calc
    (p*r)^6 = p^6 * r^6 := mul_pow p r 6
    _ ≤ (50/47 : ℚ)^6 * ((m : ℚ)+1) :=
      mul_le_mul (pow_le_pow_left₀ hp halto 6) hcola (by positivity) (by norm_num)
    _ ≤ (50/47 : ℚ)^6 * (2825 : ℚ) := by
      have : (m : ℚ) ≤ 2824 := by exact_mod_cast hm
      gcongr
      linarith
    _ < 4^6 := by norm_num
  by_contra! hn
  exact (not_le_of_gt h6) (pow_le_pow_left₀ (by norm_num) hn 6)

/-- El expediente por semilla contiene los sumandos del prefijo y los impares ordenados de la cola. -/
theorem gao (datos : ∀ n h, GarnerEnunciado.altura n h →
    ∃ (l : List ℚ) (x : ℕ → ℚ) (m : ℕ),
      (∀ a ∈ l, 0 ≤ a) ∧ masa l < 3/50 ∧ (∀ i < m, 2*(i : ℚ)+3 ≤ x i) ∧
      m ≤ 2824 ∧ PandasGao.residuo n h =
        correccion l * producto (fun i => factor (x i)) m) : PandasGao.PreguntaGao := by
  apply PandasGao.gao_de_residuo
  intro n h hh
  obtain ⟨l, x, m, hn, hs, hx, hm, he⟩ := datos n h hh
  obtain ⟨_, hp, hc⟩ := prefijo l hn (by linarith)
  have hcola := cola x m hx
  rw [he]
  apply presupuesto hp _ hcola hm
  nlinarith [mul_nonneg hp (show 0 ≤ 3/50 - masa l by linarith)]

end PandasImpares

#print axioms PandasImpares.paso
#print axioms PandasImpares.cola
#print axioms PandasImpares.prefijo
#print axioms PandasImpares.presupuesto
#print axioms PandasImpares.gao
