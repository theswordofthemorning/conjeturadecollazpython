import CodexBAvocetasDenominadorDelError

/- Codex B · R817 · Avocetas. En dos relojes distintos, los dos restos se acotan con un único error relativo. La cota vale también para un reloj en cero. -/
namespace CodexBAvocetasDosRestosUnError
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasElIntervaloDeUnaPalabra (cima tope)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {v u b t n : ℕ}

theorem compara (l : v≤n) (f : u≤b) (j : b≤n) (t : ℕ) :
    (2:ℤ)^(n-v)*3^v≤2^(n-u)*(3^b+2^(n-t)*3^v) := by
  rcases le_total v u with h|h
  · have a : (2:ℤ)^(u-v)≤3^(u-v) := pow_le_pow_left₀ (by decide) (by decide) _
    have k : (3:ℤ)^u≤3^b := pow_le_pow_right₀ (by decide) f
    rw [show n-v=n-u+(u-v) by omega,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right a (by positivity : (0:ℤ)≤3^v))
    rw [←pow_add,Nat.sub_add_cancel h]
    exact k.trans (le_add_of_nonneg_right (by positivity))
  have a : (2:ℤ)^(n-v)≤2^(n-u) := pow_le_pow_right₀ (by decide) (by omega)
  have k : (1:ℤ)≤2^(n-t) := one_le_pow₀ (by decide)
  apply mul_le_mul a _ (by positivity) (by positivity)
  exact (le_mul_of_one_le_left (by positivity) k).trans (le_add_of_nonneg_left (by positivity))

theorem palabra (l : t≤n) (x : ℕ) :
    (2:ℤ)^(n-t)*resto t x≤2^(n-peso t x)*3^peso t x := by
  have b := pocos t x
  have d := tope t x
  unfold cima at d
  have k : resto t x≤2^(t-peso t x)*3^peso t x :=
    d.trans (sub_le_self _ (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left k (by positivity : (0:ℤ)≤2^(n-t)))
  rw [←mul_assoc,←pow_add,show n-t+(t-peso t x)=n-peso t x by omega]

theorem reunion {x y : ℕ} (l : t≤n) (g : iterar n x=iterar t y) (h : u≤peso n x) :
    |(3:ℤ)^peso n x*x-2^(n-t)*3^peso t y*y|≤
    2^(n-u)*(3^peso n x+2^(n-t)*3^peso t y) := by
  have a : (3:ℤ)^peso n x*x-2^(n-t)*3^peso t y*y=
      2^(n-t)*resto t y-resto n x := by
    unfold resto
    rw [g,show (2:ℤ)^n=2^(n-t)*2^t by rw [←pow_add,Nat.sub_add_cancel l]]
    ring
  have s := (cotas n x).2.2.1
  have b := mul_nonneg (by positivity : (0:ℤ)≤2^(n-t)) (cotas t y).2.2.1
  have c := (palabra l y).trans (compara ((pocos t y).trans l) h (pocos n x) t)
  have f := palabra (le_refl n) x
  rw [tsub_self,pow_zero,one_mul] at f
  have j := (f.trans (mul_le_mul_of_nonneg_right
    (show (2:ℤ)^(n-peso n x)≤2^(n-u) from pow_le_pow_right₀ (by decide) (by omega))
    (by positivity)))
  rw [a,abs_le]
  constructor
  · have z : (0:ℤ)≤2^(n-u)*(2^(n-t)*3^peso t y) := by positivity
    rw [mul_add]
    omega
  exact (sub_le_self _ s).trans c

end CodexBAvocetasDosRestosUnError
#print axioms CodexBAvocetasDosRestosUnError.compara
#print axioms CodexBAvocetasDosRestosUnError.palabra
#print axioms CodexBAvocetasDosRestosUnError.reunion
