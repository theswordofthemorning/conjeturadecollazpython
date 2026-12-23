import CodexBCorreccionDeUnaVuelta

/- Codex B · R178. Una sola cancelación grande da un certificado
   de descenso o de cierre para todas las realizaciones enteras.
   Tras un umbral explícito distingue exactamente los retornos. -/
namespace CodexBUnaSolaCancelacion
open Salidas (iterar)
open Reinicios (peso)
open CodexBRepartoDirecto (entera exceso)
open CodexBDenominadorDelDibujo (comun margen salto)
open CodexBCorreccionDeUnaVuelta (menor positivo si_cierra)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x n G k : ℕ}
set_option maxHeartbeats 1300000

def Sello (x n : ℕ) := 3^peso n x<2^n ∧ 2^n≤(comun n x)^2

theorem regla (p : 0<x) (a : 3^peso n x<2^n) (b : exceso n x ≤ 2^n*G)
    (r : G ∣ Nat.dist x (iterar n x)) :
    iterar n x=x ∨ iterar n x+G≤x := by
  rcases eq_or_ne (iterar n x) x with e|e
  · exact .inl e
  have v := Nat.le_of_dvd (Nat.dist_pos_of_ne (Ne.symm e)) r
  have w : iterar n x < x+G := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
    rw [entera,mul_add]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a p) b
  unfold Nat.dist at v
  exact .inr (by omega)

theorem factor (n x : ℕ) : comun n x∣Nat.dist x (iterar n x) := by
  rw [salto];exact Nat.gcd_dvd_right _ _

theorem ley (p : 0<x) (t : Sello x n) :
    iterar n x=x ∨ iterar n x+comun n x≤x :=
  regla p t.1 (menor t.1 t.2).le (factor n x)

theorem no_sube (p : 0<x) (t : Sello x n) : iterar n x≤x :=
  (ley p t).elim le_of_eq (fun h=>(Nat.le_add_right _ _).trans h)

theorem obliga (p : 0<x) (r : x^2≤2^n) (t : Sello x n) : iterar n x=x := by
  have c : x≤comun n x := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (r.trans t.2)
  have g := BasesPadres.positivo n x p
  rcases ley p t with e|e
  · exact e
  omega

theorem exacto (p : 0<x) (r : (3*x+1)^2≤2^n) : Sello x n ↔ iterar n x=x := by
  have l : 0<n := by
    by_contra! h
    rw [show n=0 by omega,pow_zero,pow_two] at r
    nlinarith
  refine ⟨obliga p ((Nat.pow_le_pow_left (by omega) _).trans r),fun e=>⟨positivo p l e,?_⟩⟩
  have a := si_cierra p l e
  have b : 3*x+1≤comun n x := Nat.le_of_mul_le_mul_left
    (by rw [←pow_two];exact r.trans a) (by positivity)
  exact a.trans (by rw [pow_two];exact Nat.mul_le_mul_right _ b)

theorem bits (p : 0<x) (a : 3*x+1≤2^k) (b : 2*k≤n) :
    Sello x n ↔ iterar n x=x := by
  apply exacto p
  calc
    _ ≤ _ := Nat.pow_le_pow_left a 2
    _ = 2^(2*k) := by rw [←pow_mul,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) b

end CodexBUnaSolaCancelacion
#print axioms CodexBUnaSolaCancelacion.regla
#print axioms CodexBUnaSolaCancelacion.factor
#print axioms CodexBUnaSolaCancelacion.ley
#print axioms CodexBUnaSolaCancelacion.no_sube
#print axioms CodexBUnaSolaCancelacion.obliga
#print axioms CodexBUnaSolaCancelacion.exacto
#print axioms CodexBUnaSolaCancelacion.bits
