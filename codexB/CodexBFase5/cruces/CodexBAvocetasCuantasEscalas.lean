import CodexBAvocetasDesfase

/- Codex B · R703 · Avocetas. Aunque se acepten todas las potencias de tres, en una reunión de desfase n basta considerar un exponente adicional a lo sumo n más uno. -/
namespace CodexBAvocetasCuantasEscalas
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasDesfase (arriba distinto)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {n z B Q p q k : ℕ}

theorem desfase (b : 2≤n) (t : 0<p) (r : p≤3) (u : z<B) (v : 2^n≤2*B)
    (e : iterar n (z+Q*p)=z+Q*q) : Q≤3^(n+1)*B := by
  let a := peso n (z+Q*p)
  have l : 3^a≤3^n := Nat.pow_le_pow_right (by decide) (pocos ..)
  have g : 2^n≤3^n := Nat.pow_le_pow_left (by decide) _
  rcases lt_or_gt_of_ne (distinto b t r q a) with f|f
  · have h := arriba n (z+Q*p)
    rw [e] at h
    have c : Q*(2^n*q) ≤ 3^a*(z+2^n)+Q*(3^a*p) := calc
      _ ≤ 2^n*(z+Q*q) := by rw [mul_add];exact (le_of_eq (by ring : Q*(2^n*q)=2^n*(Q*q))).trans (Nat.le_add_left ..)
      _ ≤ _ := h.trans (le_of_eq (by unfold a;ring))
    have m : Q*(3^a*p)+Q≤Q*(2^n*q) := by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left Q f
    have d : Q≤3^a*(z+2^n) := by omega
    rw [pow_succ,mul_assoc]
    exact d.trans (Nat.mul_le_mul l (by omega))
  have h := BasesPadres.cota n (z+Q*p)
  rw [e] at h
  have c : Q*(3^a*p)≤2^n*z+Q*(2^n*q) := calc
    _ ≤ 3^a*(z+Q*p) := by rw [mul_add];exact (le_of_eq (by ring : Q*(3^a*p)=3^a*(Q*p))).trans (Nat.le_add_left ..)
    _ ≤ _ := h.trans (le_of_eq (by ring))
  have m : Q*(2^n*q)+Q≤Q*(3^a*p) := by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left Q f
  have d : Q≤2^n*z := by omega
  exact d.trans (Nat.mul_le_mul (g.trans (Nat.pow_le_pow_right (by decide) (by omega))) u.le)

theorem limite (b : 2≤n) (t : 0<p) (r : p≤3) (u : z<B) (v : 2^n≤2*B)
    (e : iterar n (z+B*3^k*p)=z+B*3^k*q) : k≤n+1 := by
  have l := desfase b t r u v e
  rw [mul_comm B] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    (Nat.le_of_mul_le_mul_right l (by omega))

end CodexBAvocetasCuantasEscalas
#print axioms CodexBAvocetasCuantasEscalas.desfase
#print axioms CodexBAvocetasCuantasEscalas.limite
