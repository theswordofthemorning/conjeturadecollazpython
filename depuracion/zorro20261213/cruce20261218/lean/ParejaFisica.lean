import TiempoLocal
import FilaRapida
import Reinicios

/-!
  Pareja física n, n+1. Se leen los bits del mismo n en ambas trayectorias.
  La primera identidad de lectura adapta lift_read de Banthia en
  Level/Descent/Density/Adjacent.lean (Apache-2.0). La segunda proyecta
  los niveles a los pesos de la fase 3.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple Finset Salidas Auditoria
open CollatzPosDens.Level.FixedTime
open scoped Classical

private theorem lift_read (p : Pt) (b u : ℕ) :
    tmap (lift p (b + 2 * u)) = lift (adv b p) u := by
  have h : lift p (b + 2 * u) = lift p b + 2 * (3 ^ p.1 * u) := by
    unfold lift
    ring
  have he : lift p (b + 2 * u) % 2 = lift p b % 2 := by omega
  have hy : 2 * lift (adv b p) u =
      3 ^ (lift p b % 2) * lift p (b + 2 * u) + lift p b % 2 := by
    change 2 * ((adv b p).2 + 3 ^ (adv b p).1 * u) = _
    rw [mul_add, adv_state, adv_level, pow_add, h]
    ring
  unfold tmap
  rw [he]
  rcases (show lift p b % 2 = 0 ∨ lift p b % 2 = 1 by omega) with h0|h1
  · rw [h0, pow_zero, one_mul, add_zero] at hy
    rw [ite_eq_left h0]
    omega
  · rw [h1,pow_one] at hy
    rw [ite_eq_right (by omega)]
    omega

theorem leer {r k : ℕ} (c : ℕ) (hr : r < 2^k) (p : Pt) :
    let x := lift p (r+2^k*c)
    iterar k x = lift (walk k r p) c ∧ p.1 + Reinicios.peso k x = (walk k r p).1 := by
  induction k generalizing r p with
  | zero =>
    rw [show r=0 by simpa using hr]
    simp only [pow_zero,one_mul,zero_add,iterar,Reinicios.peso,walk,add_zero]
    simp
  | succ k ih =>
    have hr' : r/2 < 2^k := by rw [pow_succ] at hr; omega
    have ht : r+2^(k+1)*c = r%2+2*(r/2+2^k*c) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div, pow_succ', mul_assoc]
    let b := r%2
    let u := r/2+2^k*c
    have e : lift p (b+2*u)%2 = lift p b%2 := by
      have h : lift p (b+2*u) = lift p b + 2*(3^p.1*u) := by unfold lift; ring
      omega
    have h : T (lift p (b+2*u)) = lift (adv b p) u := lift_read p b u
    dsimp only
    rw [ht,iterar,Reinicios.peso,h,e,walk,←add_assoc,←adv_level]
    exact ih hr' (adv b p)

def diferencia (k x : ℕ) := Nat.dist (Reinicios.peso k x) (Reinicios.peso k (x+1))

def visible (i x : ℕ) : Prop :=
  let k := Nat.log 2 x
  iterar k x ≠ iterar k (x+1) ∧ diferencia k x = i

theorem ventana {r k : ℕ} (hr : r < 2^k) :
    Nat.log 2 (2^k+r) = k :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow
    (by positivity : 2^k+r ≠ 0) (by rw [pow_succ]; omega)))
    (Nat.le_log_of_pow_le (by decide) (by omega))

theorem misma {r k i : ℕ} (hr : r < 2^k) (h : visible i (2^k+r)) :
    marca i (walk k r (0,0)) (walk k r (0,1)) = 1 := by
  have a := leer 1 hr (0,0)
  have b := leer 1 hr (0,1)
  have e (u : ℕ) : lift (0,u) (r+2^k*1) = 2^k+r+u := by simp only [lift,pow_zero]; ring
  dsimp only [visible] at h
  rw [ventana hr] at h
  simp only [e,add_zero,zero_add] at a b
  have ne : walk k r (0,0) ≠ walk k r (0,1) := by
    intro eq
    exact h.1 (a.1.trans ((congrArg (fun p => lift p 1) eq).trans b.1.symm))
  have d : gap (walk k r (0,0)) (walk k r (0,1)) = i := by
    rw [gap,←a.2,←b.2]
    exact h.2
  simp [marca,ne,d]

theorem octava (k i : ℕ) :
    (∑ n ∈ Ico (2^k) (2^(k+1)), costeQ (visible i) n) ≤ peso i k (0,0) (0,1) := by
  let f := costeQ (visible i)
  have ht : (∑ n ∈ Ico (2^k) (2^(k+1)), f n) = ∑ j ∈ range (2^k), f (2^k+j) := by
    have h := sum_range_add_sum_Ico f (show 2^k ≤ 2^(k+1) by rw [pow_succ]; omega)
    rw [show 2^(k+1)=2^k+2^k by rw [pow_succ]; omega,sum_range_add] at h
    rw [show 2^(k+1)=2^k+2^k by rw [pow_succ]; omega]
    exact add_left_cancel h
  rw [ht,peso,Finset.sum_div]
  refine sum_le_sum fun j hj => ?_
  by_cases h : visible i (2^k+j)
  · have m := misma (mem_range.mp hj) h
    simp only [f,costeQ,h,ite_true,m,Nat.cast_one]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; simp)
  · simp only [f,costeQ,h,ite_false]
    positivity

#print axioms leer
#print axioms ventana
#print axioms misma
#print axioms octava
end Parejas
