import MediaPagos

/-!
  Cota uniforme de altura para los dos primeros pasos y sus traslados.
  Se fija la longitud de muestra mediante la longitud de la referencia.
-/
namespace Encuentros
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
variable {a b c d e i j k m n x y z B D H K M N T : ℕ} {S U : Finset ℕ}
open Filter Topology CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage
open Ratón.Tronco Longitud Power
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1000000

theorem paso (x : ℕ) : collatz x≤4*x := by
  unfold collatz
  split <;> omega

theorem par (x : ℕ) : collatz^[2] x≤2*x := by
  change collatz (collatz x) ≤ _
  unfold collatz
  split_ifs <;> omega

theorem pares (x k : ℕ) : collatz^[2*k] x≤2^k*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,pow_succ',Nat.mul_assoc]
    exact (par _).trans (Nat.mul_le_mul_left _ ih)

theorem altura (h : i≤2*k) : collatz^[i] x≤2^(k+1)*x := by
  rcases Nat.even_or_odd i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show i=2*j by omega]
    exact (pares _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hj,Nat.add_one,Function.iterate_succ_apply']
  have ht : 4*2^j ≤ 2^(k+1) := by
    rw [show 4=(2:ℕ)^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (paso _).trans ((Nat.mul_le_mul_left _ (pares _ _)).trans ?_)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem limite (x k : ℕ) : alto x (2*k)≤2^(k+1)*x := by
  apply Finset.sup_le
  intro b hb
  obtain ⟨i,hi,_,rfl⟩ := fechas.mp hb
  exact altura hi

theorem crece (datos : Datos) (hx : Odd x) (he : ¬ Futuro.repite x)
    (hn : techoC (2^(k+1)*x)≤N) :
    N*(2*k)≤tarifa*cruce x (2*k) 1 0 N :=
  natural_distintas datos hx (varias he _) le_rfl ((arranque (limite x k)).trans hn)

theorem sublineal (datos : Datos) (hx : Odd x) :
    Futuro.repite x ↔ ∀ L, ∃ k≥L, ∃ N≥techoC (2^(k+1)*x),
      tarifa*cruce x (2*k) 1 0 N<N*(2*k) := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := acotado h
    intro L
    let k := L+tarifa*C+1
    let N := techoC (2^(k+1)*x)+1
    refine ⟨k,by unfold k;omega,N,Nat.le_succ _,?_⟩
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (hC _ _ _ _))
    rw [←Nat.mul_assoc,Nat.mul_comm N]
    exact Nat.mul_lt_mul_of_pos_right (by unfold k;omega) (Nat.succ_pos _)
  intro h
  obtain ⟨k,_,N,hn,he⟩ := h 0
  exact by_contra fun hh => he.not_ge (crece datos hx hh hn)

#print axioms paso
#print axioms par
#print axioms altura
#print axioms limite
#print axioms crece
#print axioms sublineal

end
end Encuentros
