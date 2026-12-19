import JuegoEquilibrado

/-!
  Dos colas de cualquier juego equilibrado, a tiempo entero fijo.
  El error de raíz de k por log(k+1) basta también para sumar las
  excepciones sobre los enteros positivos.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

namespace Juego
variable {α : Type} (J : Juego α)

def extremo (s : α) (k : ℕ) (ε : ℝ) (x : ℕ) := k*ε ≤ |J.saldo s k x|

theorem controla (s : α) (k : ℕ) (he : 0≤ε) :
    mediaB k (marca (J.extremo s k ε)) ≤ 2*Real.exp (-2*k*ε^2) := by
  let F := fun (u : ℝ) x => inclina (J.saldo s k) u x * Real.exp (-4*k*ε^2)
  have ht (u : ℝ) (hu : u^2=16*ε^2) : mediaB k (F u) ≤ Real.exp (-2*k*ε^2) := by
    have e : mediaB k (F u) = mediaB k (inclina (J.saldo s k) u) * Real.exp (-4*k*ε^2) := by
      simp only [mediaB,F,←sum_mul,div_mul_eq_mul_div]
    rw [e]
    apply le_trans (mul_le_mul_of_nonneg_right (J.exponencial s u k) (Real.exp_pos _).le)
    rw [←Real.exp_nat_mul,←Real.exp_add,hu]
    exact (congrArg Real.exp (by ring)).le
  have hp (u : ℝ) (x : ℕ) : 0≤F u x := by unfold F inclina; positivity
  have hi (x : ℕ) (h : J.extremo s k ε x) : 1 ≤ F (4*ε) x + F (-4*ε) x := by
    unfold extremo at h
    rcases le_total 0 (J.saldo s k x) with hz|hz
    · rw [abs_of_nonneg hz] at h
      apply le_trans _ (le_add_of_nonneg_right (hp ..))
      unfold F inclina
      rw [←Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left h he]
    rw [abs_of_nonpos hz] at h
    apply le_trans _ (le_add_of_nonneg_left (hp ..))
    unfold F inclina
    rw [←Real.exp_add,Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left h he]
  refine (cobrar (fun x => add_nonneg (hp _ x) (hp _ x)) hi k).trans ?_
  have e : mediaB k (fun x => F (4*ε) x + F (-4*ε) x) =
      mediaB k (F (4*ε))+mediaB k (F (-4*ε)) := by simp [mediaB,sum_add_distrib,add_div]
  rw [e,two_mul]
  exact add_le_add (ht _ (by ring)) (ht _ (by ring))

def ancho (k : ℕ) := Real.sqrt ((k:ℝ)*Real.log ((k:ℝ)+1))

def mala (s : α) (k x : ℕ) := ancho k ≤ |J.saldo s k x|

theorem alta (s : α) (k : ℕ) :
    mediaB k (marca (J.mala s k)) ≤ 2*(1/((k:ℝ)+1)^2) := by
  have ht : (0:ℝ)≤Real.log ((k:ℝ)+1) := Real.log_nonneg (by simp)
  let a := ancho k / k
  have he : ancho k=(k:ℝ)*a := by
    rcases Nat.eq_zero_or_pos k with e|e
    · simp [e,ancho,a]
    exact (mul_div_cancel₀ _ (by positivity)).symm
  have ha : a^2 * k = Real.log ((k:ℝ)+1) := by
    rcases Nat.eq_zero_or_pos k with e|e
    · simp [e]
    unfold a ancho
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have h : J.mala s k = J.extremo s k a := by funext x;unfold mala extremo;rw [he]
  rw [h]
  apply (J.controla s k (show 0≤a by unfold a ancho; positivity)).trans
  rw [show -2*(k:ℝ)*a^2=-(2*Real.log ((k:ℝ)+1)) by rw [←ha];ring,
    Real.exp_neg,two_mul (Real.log _),Real.exp_add,Real.exp_log (by positivity),sq,one_div]

theorem cuadrados :
    Summable (fun k : ℕ => 2*(1/((k:ℝ)+1)^2)) := by
  let a := fun k : ℕ => (4:ℝ)/(k+1)
  apply summable_of_sum_range_le (c:=4) (fun _ => by positivity)
  intro n
  calc
    _ ≤ ∑ k∈range n, (a k-a (k+1)) := by
      apply sum_le_sum
      intro k _
      unfold a
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    _ = a 0-a n := sum_range_sub' a n
    _ ≤ 4 := by simpa [a] using sub_le_self (a 0) (show 0≤a n by unfold a;positivity)

theorem cobra (s : α) : rara (J.mala s) := by
  constructor
  · intro k n r
    have e : J.mala s k (2^k*n+r) ↔ J.mala s k r := by
      rw [mala,mala,J.periodico]
    exact if_congr e rfl rfl
  exact Summable.of_nonneg_of_le (fun k => by rw [proporcion]; positivity) (J.alta s) cuadrados

end Juego

#print axioms Juego.controla
#print axioms Juego.alta
#print axioms Juego.cuadrados
#print axioms Juego.cobra
end
end Baile
