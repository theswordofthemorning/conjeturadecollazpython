import CodexBRelojCiclico

/- Codex B · Una vuelta de C con W entradas impares y H divisiones
   cumple 3W < 2H y H ≤ 2W. El extremo superior fuerza el paso por 1. -/
namespace CodexBCotaCiclo
open Hienas CodexBRelojCiclico CodexBSaldoRelativo IgualdadIdentitaria
variable {d z s x : ℕ}

theorem sup (d x : ℕ) :
    2^mitades d x*C^[d] x≤4^triples d x*x := by
  induction d generalizing x with
  | zero => simp [mitades,triples]
  | succ d ih =>
    have g := ih (C x)
    rw [mitades,triples,Function.iterate_succ_apply]
    by_cases p : x%2=0
    · rw [ite_eq_left p,ite_eq_left p,zero_add,pow_add,pow_one,mul_assoc]
      apply (Nat.mul_le_mul_left 2 g).trans
      rw [mul_left_comm 2,show 2*C x=x by rw [C_par p];omega]
    rw [ite_eq_right p,ite_eq_right p,zero_add,pow_add,pow_one,mul_assoc]
    apply g.trans
    rw [mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (by rw [C_impar (by omega)];omega)

theorem estricta (d x : ℕ) (q : 0<triples d x)
    (v : ∀ i, C^[i] x≠1) : 2^mitades d x*C^[d] x<4^triples d x*x := by
  induction d generalizing x with
  | zero => simp [triples] at q
  | succ d ih =>
    rw [triples] at q
    rw [mitades,triples,Function.iterate_succ_apply]
    by_cases p : x%2=0
    · have g := ih (C x) (by rw [ite_eq_left p] at q;omega)
        (fun i=>by rw [←Function.iterate_succ_apply];exact v _)
      rw [ite_eq_left p,ite_eq_left p,zero_add,pow_add,pow_one,mul_assoc]
      apply (Nat.mul_lt_mul_of_pos_left g (by decide : 0<2)).trans_eq
      rw [mul_left_comm 2,show 2*C x=x by rw [C_par p];omega]
    rw [ite_eq_right p,ite_eq_right p,zero_add,pow_add,pow_one,mul_assoc]
    apply (sup d (C x)).trans_lt
    rw [mul_left_comm 4]
    have r : x≠1 := v 0
    exact Nat.mul_lt_mul_of_pos_left (by rw [C_impar (by omega)];omega) (by positivity)

theorem punto (v : 0<z) (s : ℕ) : 0<final z s := by
  by_contra! t
  have h := cota_inferior s z
  unfold final at t
  rw [Nat.eq_zero_of_le_zero t,mul_zero] at h
  omega

theorem inferior (v : 0<z) (p : 0<largo z s) : 3*W z s<2*H z s := by
  have l := (invariante (largo z s) (final z s)).1
  rw [vuelta] at l
  have t : 3^W z s≤2^H z s := Nat.le_of_mul_le_mul_right l (punto v _)
  have h : 2^(3*W z s)<2^(2*H z s) := by
    rw [pow_mul,Nat.mul_comm 2 (H z s),pow_mul]
    have b : (2^3)^W z s<(3^2)^W z s := Nat.pow_lt_pow_left (by decide) (impares v p).ne'
    rw [←pow_mul (3:ℕ),Nat.mul_comm 2 (W z s),pow_mul (3:ℕ)] at b
    exact b.trans_le (Nat.pow_le_pow_left t _)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h

theorem superior (v : 0<z) (s : ℕ) : H z s≤2*W z s := by
  have t := sup (largo z s) (final z s)
  rw [vuelta] at t
  have l : 2^H z s≤2^(2*W z s) := by
    rw [pow_mul]
    exact Nat.le_of_mul_le_mul_right t (punto v _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp l

theorem extremo (v : 0<z) (p : 0<largo z s) (e : H z s=2*W z s) : Identicos z 1 := by
  by_contra g
  have u : ∀ i, C^[i] (final z s)≠1 := by
    intro i a
    apply g
    refine ⟨i+s,0,?_⟩
    rw [avance,Function.iterate_add_apply]
    exact a
  have t := estricta _ _ (impares v p) u
  rw [vuelta] at t
  change 2^H z s*final z s<4^W z s*final z s at t
  rw [e,pow_mul] at t
  exact lt_irrefl _ t

end CodexBCotaCiclo
#print axioms CodexBCotaCiclo.inferior
#print axioms CodexBCotaCiclo.superior
#print axioms CodexBCotaCiclo.extremo
