import SoloDos

/-!
  Una banda fija se paga incluso para plazos cortos y para partículas de
  pendientes distintas. Se mantienen ambas coordenadas hasta el final.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple Finset Auditoria Salidas
open scoped Classical
variable {k m x : ℕ} {p q : Pt}

def estrechas (i : ℕ) (p q : Pt) (k x : ℕ) :=
  ¬ juntas k x p q ∧ gap (walk k x p) (walk k x q) = i

theorem indice (hm : 0<m) (i : ℕ) (p q : Pt) :
    Summable (costeQ (fun x => estrechas i p q (plazo m x) x)) := by
  let g := fun k r => (Parejas.marca i (walk k r p) (walk k r q):ℝ)
  have hs : Summable (media g) := by
    have hp : 0 ≤ v 0 p := by simp [v]
    have hq : 0 ≤ v 0 q := by simp [v]
    exact summable_of_sum_range_le (fun j =>
      div_nonneg (sum_nonneg fun r _ => Nat.cast_nonneg _) (by positivity))
      (fun n => Parejas.ocupacion i n hp hq)
  refine transferencia ?_ ?_ ?_ hs hm
  · intro k n j
    simp only [g,periodo]
  · intro k j
    exact Nat.cast_nonneg _
  · rintro k j ⟨hne,hg⟩
    unfold juntas at hne
    simp [g,Parejas.marca,hne,hg]

theorem acotadas (hm : 0<m) (B : ℕ) (p q : Pt) :
    Summable (costeQ (fun x => let k := plazo m x
      ¬juntas k x p q ∧ gap (walk k x p) (walk k x q) ≤ B)) := by
  refine suma_subconjunto ?_ (finita (range (B+1)) (fun i => indice hm i p q))
  exact fun _ h => ⟨_,mem_range.mpr (Nat.lt_succ_of_le h.2),h.1,rfl⟩

theorem fisica (k x : ℕ) (p : Pt) :
    iterar k (lift p x) = lift (walk k x p) (x/2^k) ∧
    p.1 + Reinicios.peso k (lift p x) = (walk k x p).1 := by
  have h := Parejas.leer (x/2^k) (Nat.mod_lt x (by positivity : (0:ℕ)<2^k)) p
  rw [Nat.mod_add_div,mismo_resto] at h
  exact h

theorem levanta (x a : ℕ) : lift (0,a) x = x+a := by simp [lift,add_comm]

theorem vecino (k x a : ℕ) : (walk k x (0,a)).1 = Reinicios.peso k (x+a) := by
  simpa only [levanta,zero_add] using (fisica k x (0,a)).2.symm

theorem diferencia (k x : ℕ) :
    gap (walk k x (0,0)) (walk k x (0,1)) = Parejas.diferencia k x := by
  rw [gap,vecino,vecino,add_zero]
  rfl

theorem banda (hm : 0<m) (B : ℕ) :
    Summable (costeQ (fun x => let k := plazo m x
      ¬juntas k x (0,0) (0,1) ∧ Parejas.diferencia k x ≤ B)) := by
  simpa only [diferencia] using acotadas hm B (0,0) (0,1)

theorem cabe (hx : 0<x) (m : ℕ) : 2^plazo m x ≤ x :=
  (Nat.pow_le_pow_right (by decide) (Nat.div_le_self (Nat.log 2 x) m)).trans
    (Nat.pow_log_le_self 2 hx.ne')

#print axioms indice
#print axioms acotadas
#print axioms fisica
#print axioms levanta
#print axioms vecino
#print axioms diferencia
#print axioms banda
#print axioms cabe
end TresPistas
