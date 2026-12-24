import CodexBAvocetasDosCoeficientes

/- Codex B · R658 · Avocetas. El corte de la representación es efectivo y lineal en el margen e una vez fijados M y P. -/
namespace CodexBAvocetasUmbral
open Salidas (T iterar)
open Reinicios (peso)
open CodexBPesoDeUnaOrbitaAcotada (Acotada)
open CodexBAvocetasContraccion (bits tope positivo radio)
open CodexBAvocetasUltimos (rama)
open CodexBAvocetasVentanaCiclica (localiza)
open CodexBAvocetasDosCoeficientes (umbral Comparte reduce)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def cantidad (M P e : ℕ) := 2*(radio M P e+e)+bits (M+P)+e
def inicio (M P e : ℕ) := 2*cantidad M P e+bits M

variable {x M P p q d e : ℕ}

theorem crece (d x : ℕ) : 2^d*iterar d x ≤ 4^peso d x*x := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    have g : 2*T x ≤ 4^(x%2)*x := by
      rw [T]
      split
      next v => rw [v,pow_zero];omega
      next v => rw [show x%2=1 by omega,pow_one];omega
    rw [iterar,peso,pow_succ',mul_assoc,pow_add]
    exact (Nat.mul_le_mul_left _ (ih _)).trans (by
      rw [mul_left_comm,mul_comm (4^(x%2)),mul_assoc]
      exact Nat.mul_le_mul_left _ g)

theorem peso_grande (a : 0<x) (u : Acotada x M) (h : inicio M P e≤d) :
    cantidad M P e≤peso d x := by
  have y : x≤M := by simpa only [iterar] using u 0
  have g : 2^d<2^(2*peso d x+bits M) := calc
    _ ≤ 2^d*iterar d x := Nat.le_mul_of_pos_right _ (positivo a _)
    _ ≤ 4^peso d x*x := crece ..
    _ < 4^peso d x*2^bits M := Nat.mul_lt_mul_of_pos_left (y.trans_lt (tope _)) (by positivity)
    _ = _ := by rw [pow_add,pow_mul];rfl
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp g
  unfold inicio at h
  omega

theorem grande (a : 0<x) (u : Acotada x M) (h : inicio M P e≤d) :
    2^e*M<3^peso (d+radio M P e) x ∧ umbral M P (radio M P e+e)≤3^peso d x/2^e := by
  have b : 2^cantidad M P e ≤ 3^peso d x :=
    (Nat.pow_le_pow_right (by decide) (peso_grande a u h)).trans (Nat.pow_le_pow_left (by decide) _)
  constructor
  · have f : M<2^(2*(radio M P e+e)+bits (M+P)) :=
      ((Nat.le_add_right M P).trans_lt (tope _)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Cota.sumaPeso]
    apply lt_of_lt_of_le _ (b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    rw [cantidad,pow_add _ _ e,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right f (by positivity)
  rw [Nat.le_div_iff_mul_le (by positivity),umbral,←pow_add]
  exact b

theorem finito (a : 0<x) (u : Acotada x M) (l : p≤P) (f : q≤P)
    (h : inicio M P e≤d) :
    Cita (d+radio M P e+e) (rama x (d+radio M P e) p) (rama x (d+radio M P e) q) ↔
    Comparte (iterar d x) (radio M P e) (3^peso d x%2^e) e p q := by
  obtain ⟨s,t⟩ := grande a u h
  exact (localiza a u l f s).trans (reduce (u _) l f t)

end CodexBAvocetasUmbral
#print axioms CodexBAvocetasUmbral.crece
#print axioms CodexBAvocetasUmbral.peso_grande
#print axioms CodexBAvocetasUmbral.grande
#print axioms CodexBAvocetasUmbral.finito
