/- Si los valores están por encima de 255, cada paso impar
   multiplica por lo sumo por 769/512. -/
import SumaParidades
namespace ContraccionParidades
open Salidas PalabrasExcursion
variable {h k x w : Nat}

theorem cota (h x : Nat) (p : ∀ i, i<h → 256≤iterar i x) :
    2^h*256^(cuenta h x)*iterar h x≤769^(cuenta h x)*x := by
  induction h generalizing x with
  | zero => simp [cuenta,iterar]
  | succ h ih =>
    have a : 256≤x := p 0 (by omega)
    have q := ih (T x) (fun i t => p (i+1) (by omega))
    have v : 2*256^(x%2)*T x≤769^(x%2)*x := by
      by_cases e : x%2=0
      · rw [e]; unfold T; split <;> omega
      rw [show x%2=1 by omega]; unfold T; split <;> omega
    rw [cuenta,Nat.pow_succ',Nat.pow_add,Nat.pow_add,iterar]
    calc
      _ = (2*256^(x%2))*(2^h*256^(cuenta h (T x))*iterar h (T x)) := by ac_rfl
      _ ≤ (2*256^(x%2))*(769^(cuenta h (T x))*T x) := Nat.mul_le_mul_left _ q
      _ = 769^(cuenta h (T x))*(2*256^(x%2)*T x) := by ac_rfl
      _ ≤ 769^(cuenta h (T x))*(769^(x%2)*x) := Nat.mul_le_mul_left _ v
      _ = _ := by ac_rfl

theorem ampliar (p : ∀ i, i<h → 256≤iterar i x) (b : cuenta h x≤w) :
    2^h*256^w*iterar h x≤769^w*x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.pow_add 256,Nat.pow_add 769]
  calc
    _ = 256^d*(2^h*256^(cuenta h x)*iterar h x) := by ac_rfl
    _ ≤ 769^d*(769^(cuenta h x)*x) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (cota h x p)
    _ = _ := by ac_rfl

theorem suma (a b x : Nat) :
    cuenta (a+b) x=cuenta a x+cuenta b (iterar a x) := by
  induction a generalizing x with
  | zero => simp [cuenta,iterar]
  | succ a ih =>
    rw [Nat.succ_add,cuenta,cuenta,iterar,ih]
    omega

theorem bloques (b : Nat) (v : ∀ j, j<b → cuenta h (iterar (j*h) x)≤w) :
    cuenta (b*h) x≤b*w := by
  induction b with
  | zero => simp [cuenta]
  | succ b ih =>
    have a := ih (fun j t => v j (by omega))
    rw [Nat.succ_mul,suma,Nat.succ_mul]
    exact Nat.add_le_add a (v b (by omega))

theorem tasa (k : Nat) :
    769^(128*(5*k))*2^(8*k)≤2^(128*(8*k))*256^(128*(5*k)) := by
  rw [← Nat.mul_assoc,← Nat.mul_assoc 128 8,Nat.pow_mul 769,
    Nat.pow_mul 2 8,Nat.pow_mul 2 (128*8),Nat.pow_mul 256,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) _

theorem precisa (g : 0<x) (a : x<2^(8*k))
    (p : ∀ i, i<128*(8*k) → 256≤iterar i x) :
    ∃ j, j<128 ∧ 5*k<cuenta (8*k) (iterar (j*(8*k)) x) := by
  apply Classical.byContradiction
  intro e
  have b := bloques (h:=8*k) (w:=5*k) (x:=x) 128
    (fun j t => Nat.le_of_not_lt fun u => e ⟨j,t,u⟩)
  have q := ampliar p b
  have t := Nat.mul_lt_mul_of_pos_left a (Nat.pow_pos (n:=128*(5*k)) (by decide : 0<769))
  have u := Nat.lt_of_le_of_lt q (Nat.lt_of_lt_of_le t (tasa k))
  exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_right _ (TerminalesHuella.positivo g _)) u

end ContraccionParidades
#print axioms ContraccionParidades.cota
#print axioms ContraccionParidades.bloques
#print axioms ContraccionParidades.tasa
#print axioms ContraccionParidades.precisa
