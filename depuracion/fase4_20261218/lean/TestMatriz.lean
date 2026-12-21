import PotenciaDirigida

/- Paso de un test entero con potencias redondeadas a desigualdades
   entre números reales, con el signo apropiado en cada factor. -/
namespace TestMatriz
open PotenciaDirigida
noncomputable section

def Dominio (A H Z : ℝ) : Prop :=
  Z < 2*A ∧ Z < 2*H ∧ A*Z^2 ≤ (2*A-Z)*(2*H-Z)

def Cabe (c s t : ℝ) : Prop :=
  Dominio ((2:ℝ)^t) (3^(t*c)) (2^(t*s))

structure Fila (c s t : ℝ) : Prop where
  tiempo : 0<t
  sube : c ≤ s
  tope : (s-c)*t ≤ 1/20
  matriz : Cabe c s t

def test (a b h z : ℕ) : Prop :=
  z<2*a ∧ z<2*h ∧ b*z^2 ≤ (2*a-z)*(2*h-z)*unidad
instance (a b h z : ℕ) : Decidable (test a b h z) := by unfold test; infer_instance

theorem traduce {a b h z : ℕ} (e : test a b h z)
    {A H Z : ℝ} (L : valor a ≤ A) (U : A ≤ valor b)
    (V : valor h ≤ H) (W : Z ≤ valor z) (p : 0 ≤ Z) : Dominio A H Z := by
  obtain ⟨x,y,v⟩ := e
  have I : valor z < 2 * valor a := by
    unfold valor
    rw [←mul_div_assoc,div_lt_div_iff_of_pos_right pos]
    exact_mod_cast x
  have J : valor z < 2 * valor h := by
    unfold valor
    rw [←mul_div_assoc,div_lt_div_iff_of_pos_right pos]
    exact_mod_cast y
  have u := pos
  have K : valor b * valor z^2 ≤ (2*valor a-valor z)*(2*valor h-valor z) := by
    have d : (b:ℝ)*z^2 ≤ (2*(a:ℝ)-z)*(2*(h:ℝ)-z)*unidad := by
      have g : ((b*z^2:ℕ):ℝ) ≤ (((2*a-z)*(2*h-z)*unidad:ℕ):ℝ) := by exact_mod_cast v
      push_cast [Nat.cast_sub x.le,Nat.cast_sub y.le] at g
      exact g
    unfold valor
    rw [←mul_div_assoc,←mul_div_assoc,←sub_div,←sub_div,div_pow,div_mul_div_comm,
        div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)
      _ = _ := by ring
  have f : 0≤A := (basal _).trans L
  refine ⟨by linarith,by linarith,?_⟩
  calc
    _ ≤ valor b * valor z^2 := mul_le_mul U (pow_le_pow_left₀ p W _) (sq_nonneg _) (basal _)
    _ ≤ _ := K
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

def inferior (b i : ℕ) := pot 0 21 b i
def superior (b i : ℕ) := pot 1 21 b i

def comprueba (c s t : ℕ) : Prop :=
  0<t ∧ c≤s ∧ (s-c)*t≤50000 ∧ t*10000<2^21 ∧ t*s<2^21 ∧
  test (inferior inferior2 (t*10000)) (superior superior2 (t*10000))
    (inferior inferior3 (t*c)) (superior superior2 (t*s))

instance (c s t : ℕ) : Decidable (comprueba c s t) := by unfold comprueba; infer_instance

theorem inferior_real (b n : ℕ) (h : n<2^21) {x : ℝ} (l : valor b ≤ raiz x) (p : 0≤x) :
    valor (inferior b n) ≤ x^((n:ℝ)/1000000) := by
  apply (cotas b n h).1.trans
  rw [div_eq_mul_inv,mul_comm,Real.rpow_mul_natCast p]
  exact pow_le_pow_left₀ (basal _) l _

theorem superior_real (n : ℕ) (h : n<2^21) :
    (2:ℝ)^((n:ℝ)/1000000) ≤ valor (superior superior2 n) := by
  apply le_trans _ (cotas superior2 n h).2
  rw [div_eq_mul_inv,mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  exact pow_le_pow_left₀ ((basal _).trans dos.1) dos.2 _

theorem valida {c s t : ℕ} (h : comprueba c s t) :
    Fila ((c:ℝ)/10000) ((s:ℝ)/10000) ((t:ℝ)/100) := by
  obtain ⟨v,e,p,A,Z,d⟩ := h
  have H : t*c < 2^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ e) Z
  have f : (c:ℝ) ≤ s := by exact_mod_cast e
  have u : (((s-c)*t:ℕ):ℝ) ≤ (50000:ℝ) := by exact_mod_cast p
  push_cast [Nat.cast_sub e] at u
  refine ⟨by positivity,by linarith,by linarith,?_⟩
  unfold Cabe
  have i : (t:ℝ)/100 = ↑(t*10000:ℕ)/(1000000:ℝ) := by push_cast;ring
  have j (n : ℕ) : (t:ℝ)/100 * (n/10000) = ↑(t*n:ℕ)/(1000000:ℝ) := by push_cast;ring
  rw [j,j,i]
  exact traduce d (inferior_real _ _ A dos.1 (by norm_num))
    (superior_real _ A) (inferior_real _ _ H tres (by norm_num))
    (superior_real _ Z) (by positivity)

theorem neutra : Fila 1 1 1 := by
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Cabe,Dominio]

end
end TestMatriz

#print axioms TestMatriz.traduce
#print axioms TestMatriz.valida
#print axioms TestMatriz.neutra
