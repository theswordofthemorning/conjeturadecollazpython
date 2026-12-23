import CodexBMarcasEnElDibujo

/- Codex B · R178. Dos cotas para el numerador afín. El
   extremo superior corresponde a colocar al final los impares.
   El inferior sólo usa la contribución del primero. -/
namespace CodexBCorreccionDeUnaVuelta
open Salidas (iterar)
open Reinicios (peso)
open CodexBRepartoDirecto (entera exceso paso)
open CodexBDenominadorDelDibujo (distintos margen comun salto)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x n P G : ℕ}
set_option maxHeartbeats 1550000

theorem arriba (n x : ℕ) : 2^peso n x*(exceso n x+2^n) ≤ 2^n*3^peso n x := by
  have h := RelojPar.altos n x
  rw [mul_add,mul_one,entera,add_assoc,mul_add,Nat.add_le_add_iff_left] at h
  apply (Nat.mul_le_mul_left (2^peso n x) h).trans
  rw [mul_left_comm,mul_comm (3^_),←pow_add,Nat.add_sub_of_le (Cota.tope _ _)]

theorem abajo (p : 0<peso n x) : 3^peso n x≤3*exceso n x := by
  induction n with
  | zero => rw [peso] at p;omega
  | succ i ih =>
    rw [Cota.sumaPeso,show peso 1 (iterar i x) = iterar i x%2 by simp [peso]] at p ⊢
    rw [paso,pow_add]
    rcases Nat.eq_zero_or_pos (peso i x) with a|a
    · have v : iterar i x%2=1 := by omega
      rw [v,a,pow_zero,pow_one]
      have : 0<2^i := by positivity
      omega
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ (ih a)
      _ ≤ _ := by nlinarith [Nat.zero_le (2^i*(iterar i x%2))]

theorem raiz {P A : ℕ} (h : 3^P<A) (u : A≤G^2) :
    3^P<2^P*G := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow,pow_two (3^P),←pow_mul,mul_comm P 2,pow_mul]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) _) (h.trans_le u)
    (by positivity)

theorem menor (t : 3^peso n x < 2^n) (u : 2^n≤G^2) : exceso n x < 2^n*G := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^peso n x)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ (2^n))
    _ ≤ _ := arriba _ _
    _ < 2^n*(2^peso n x*G) := Nat.mul_lt_mul_of_pos_left (raiz t u) (by positivity)
    _ = _ := by ring

theorem positivo (p : 0<x) (l : 0<n) (e : iterar n x=x) : 3^peso n x < 2^n := by
  have a := BasesPadres.cota n x
  rw [e] at a
  exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right a p) (Ne.symm (distintos l _))

theorem si_cierra (p : 0<x) (l : 0<n) (e : iterar n x=x) :
    2^n≤(3*x+1)*comun n x := by
  have h := positivo p l e
  have a := entera n x
  rw [e] at a
  have c : 3^peso n x+(2^n-3^peso n x)=2^n := Nat.add_sub_of_le h.le
  have s : exceso n x=(2^n-3^peso n x)*x := by rw [Nat.sub_mul,a,Nat.add_sub_cancel_left]
  have f : 0<peso n x := (CodexBConstanteDeLaVuelta.positivo n x).mp
    (by rw [s];exact Nat.mul_pos (by omega) p)
  have b := abajo f
  rw [s] at b
  rw [salto,e,Nat.dist_self,Nat.gcd_zero_right,margen,Nat.dist_comm,Nat.dist_eq_sub_of_le h.le]
  nlinarith only [c,b]

end CodexBCorreccionDeUnaVuelta
#print axioms CodexBCorreccionDeUnaVuelta.arriba
#print axioms CodexBCorreccionDeUnaVuelta.abajo
#print axioms CodexBCorreccionDeUnaVuelta.raiz
#print axioms CodexBCorreccionDeUnaVuelta.menor
#print axioms CodexBCorreccionDeUnaVuelta.positivo
#print axioms CodexBCorreccionDeUnaVuelta.si_cierra
