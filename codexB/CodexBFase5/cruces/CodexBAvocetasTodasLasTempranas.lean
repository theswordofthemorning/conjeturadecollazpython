import CodexBAvocetasPorDesfaseYEscala

/- Codex B · R709 · Avocetas. Se suman las dos orientaciones, todas las escalas y todas las fechas anteriores a la ventana. La pérdida adicional es sólo lineal en d. -/
namespace CodexBAvocetasTodasLasTempranas
open Finset
open CodexBAvocetasLibreEnEscalaFinita (Anterior)
open CodexBAvocetasPorDesfaseYEscala (cuenta)
open scoped Classical

noncomputable def iniciales (d j u p q : ℕ) :=
  (range (2^d)).filter (Anterior d j u p q)

noncomputable def dos (d j u : ℕ) :=
  iniciales d j u 2 3 ∪ iniciales d j u 3 2

noncomputable def escalas (d j : ℕ) := (range (d+7)).biUnion (dos d j)
noncomputable def todas (d : ℕ) := (range (d+1)).biUnion (escalas d)

variable {d j p q : ℕ}

theorem una (l : j≤d) (a : p≤3) (t : 2≤q) (u : ℕ) :
    16^(d+5)*(iniciales d j u p q).card≤8*31^(d+5-j)*22^j := by
  have g := cuenta (S:=iniciales d j u p q) (u:=u) (j:=j) (by omega : 4≤d+5-j) a t
    (fun i h=>(mem_filter.mp h).2.2)
  rwa [show j+(d+5-j)=d+5 by omega] at g

theorem junta (l : j≤d) (u : ℕ) :
    16^(d+5)*(dos d j u).card≤16*31^(d+5-j)*22^j := by
  apply (Nat.mul_le_mul_left _ (card_union_le ..)).trans
  rw [mul_add]
  have a := una l (by decide : 2≤3) (by decide : 2≤3) u
  have b := una l (by decide : 3≤3) (by decide : 2≤2) u
  exact (Nat.add_le_add a b).trans (le_of_eq (by ring))

theorem por_fecha (l : j≤d) :
    16^(d+5)*(escalas d j).card≤(d+7)*(16*31^(d+5-j)*22^j) := by
  apply (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans (Finset.sum_le_sum (g:=fun _=>16*31^(d+5-j)*22^j) (fun u _=>junta l u))
  rw [sum_const,smul_eq_mul,card_range]

theorem serie (d : ℕ) :
    ∑ j ∈ range (d+1),31^(d+5-j)*22^j≤4*31^(d+5) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ']
    have f (j : ℕ) : 31^(d+1+5-(j+1))*22^(j+1)=22*(31^(d+5-j)*22^j) := by
      rw [show d+1+5-(j+1)=d+5-j by omega,pow_succ]
      ring
    simp only [f,←mul_sum,tsub_zero,pow_zero,mul_one]
    rw [show d+1+5=d+5+1 by omega,pow_succ 31 (d+5)]
    omega

theorem suma (d : ℕ) :
    16^(d+5)*(todas d).card≤64*(d+7)*31^(d+5) := by
  apply (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans (Finset.sum_le_sum (g:=fun j=>(d+7)*(16*31^(d+5-j)*22^j))
    (fun j h=>por_fecha (Nat.le_of_lt_succ (mem_range.mp h))))
  simp only [mul_assoc,←mul_sum]
  exact (Nat.mul_le_mul_left (d+7) (Nat.mul_le_mul_left 16 (serie d))).trans (le_of_eq (by ring))

end CodexBAvocetasTodasLasTempranas
#print axioms CodexBAvocetasTodasLasTempranas.una
#print axioms CodexBAvocetasTodasLasTempranas.junta
#print axioms CodexBAvocetasTodasLasTempranas.por_fecha
#print axioms CodexBAvocetasTodasLasTempranas.serie
#print axioms CodexBAvocetasTodasLasTempranas.suma
