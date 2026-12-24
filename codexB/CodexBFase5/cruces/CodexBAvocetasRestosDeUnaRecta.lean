import CodexBAvocetasRuedaDelPeso

/- Codex B · R719 · Avocetas. Al cambiar de potencia alta se conservan las desigualdades estrictas de cada extremo. La recta puede tener pendiente cero o negativa. -/
namespace CodexBAvocetasRestosDeUnaRecta
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasContraccion (bits tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasDesfase (arriba)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def comienzo (n M : ℕ) := n+bits (2^n+M)
def dif (n x : ℕ) : ℤ := 3^peso n x-2^n
def resto (n x : ℕ) : ℤ := 2^n*iterar n x-3^peso n x*x

theorem signo {d a c x z : ℤ} (l : -x<c) (h : c<x)
    (p : 0<d) (a₀ : 0<z) (f : d*z=a*x+c) : 0≤a := by
  by_contra! t
  have u : a*x≤(-1)*x := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have b := mul_pos p a₀
  omega

theorem mantiene {d a c x y z v : ℤ} (t : d≠0) (p : 0<z) (l : -x<c) (h : c<x)
    (u : -y<c) (r : c<y) (f : d*z=a*x+c) (g : d*v=a*y+c) : 0<v := by
  have hecho {D A C : ℤ} (b : 0<D) (l₁ : -x<C) (h₁ : C<x)
      (u₁ : -y<C) (r₁ : C<y) (e : D*z=A*x+C) (s : D*v=A*y+C) : 0<v := by
    have a₁ := signo l₁ h₁ b p e
    by_cases a₂ : A=0
    · rw [a₂,zero_mul,zero_add] at e s
      have := mul_left_cancel₀ b.ne' (e.trans s.symm)
      omega
    have a₃ : 1*y≤A*y := mul_le_mul_of_nonneg_right (by omega) (by omega)
    by_contra! q
    have := mul_nonpos_of_nonneg_of_nonpos b.le q
    omega
  rcases lt_or_gt_of_ne t with b|b
  · exact hecho (D:=-d) (A:=-a) (C:=-c) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by linear_combination -f) (by linear_combination -g)
  exact hecho b l h u r f g

theorem cotas (n x : ℕ) :
    -(3:ℤ)^n≤dif n x ∧ dif n x≤3^n ∧ 0≤resto n x ∧ resto n x≤3^n*2^n := by
  have a : (2:ℤ)^n≤3^n := by exact_mod_cast Nat.pow_le_pow_left (by decide : 2≤3) n
  have b : (3:ℤ)^peso n x≤3^n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<3) (pocos n x)
  have c := BasesPadres.cota n x
  have e := arriba n x
  rw [mul_add] at e
  have f := mul_le_mul_of_nonneg_right b (show (0:ℤ)≤2^n by positivity)
  unfold dif resto
  have w : (0:ℤ)≤3^peso n x := by positivity
  have y : (0:ℤ)≤2^n := by positivity
  zify at c e
  omega

theorem margen {n M w : ℕ} (f : comienzo n M≤w) (x : ℕ) :
    |resto n x| + |dif n x| * M < (3:ℤ)^w := by
  obtain ⟨a,b,c,d⟩ := cotas n x
  have u : |dif n x|≤3^n := abs_le.mpr ⟨a,b⟩
  have t : (2:ℤ)^n+M<3^bits (2^n+M) := by
    exact_mod_cast (tope (2^n+M)).trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  rw [abs_of_nonneg c]
  calc
    _ ≤ (3:ℤ)^n*2^n+3^n*(M:ℤ) := add_le_add d (mul_le_mul_of_nonneg_right u (by positivity))
    _ < (3:ℤ)^n*3^bits (2^n+M) := by rw [←mul_add];exact mul_lt_mul_of_pos_left t (by positivity)
    _ ≤ (3:ℤ)^w := by rw [←pow_add];exact pow_le_pow_right₀ (by decide) f

end CodexBAvocetasRestosDeUnaRecta
#print axioms CodexBAvocetasRestosDeUnaRecta.signo
#print axioms CodexBAvocetasRestosDeUnaRecta.mantiene
#print axioms CodexBAvocetasRestosDeUnaRecta.cotas
#print axioms CodexBAvocetasRestosDeUnaRecta.margen
