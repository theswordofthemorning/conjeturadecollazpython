import PotenciasCercanas
import LeyConjunta

/-! Traducción explícita entre los tres relojes del laboratorio y de
Banthia. Toda referencia al período clásico cuenta cada 3x+1 y su
división obligatoria por dos como dos pasos. -/
namespace ConexionCiclos
open Salidas Reinicios Raices Winding Winding.Shift
variable {m x i n : ℕ}

theorem mismo (x n : ℕ) : shortcut^[n] x = iterar n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    rfl

theorem misma_cuenta (x n : ℕ) : oddCount x n = peso n x := by
  induction n generalizing x with
  | zero => exact oddCount_zero x
  | succ n ih =>
    rw [peso,Nat.add_comm n 1, oddCount_add,oddCount_succ,oddCount_zero,
      Function.iterate_zero_apply,zero_add,Function.iterate_one,ih]
    rfl

theorem minimo (hm : Minimo m) (h : 1 < m) : PrecioVisitante.Minimo m := by
  refine ⟨h, ?_⟩
  intro j l y hy e
  rw [mismo,mismo] at e
  exact hm.2 y hy (QuinceMenos.encuentro e.symm)

theorem piso (hs : SmallDescent 64) (hm : Minimo m) (h : 1 < m) :
    2^64 ≤ m := by
  have ho := (PrecioVisitante.piso (Winding.Slope.Bounded.Eight.of_descent hs).1
    (minimo hm h)).1
  by_contra! ht
  obtain ⟨j,hj⟩ := hs m h ht ho
  rw [mismo] at hj
  exact hj.not_ge (hm.2 _ (BasesPadres.positivo _ _ hm.1) (QuinceMenos.encuentro
    (i := j) (j := 0) rfl))

theorem clasico (x n : ℕ) :
    Collatz.after x (n + peso n x) = iterar n x ∧
    Collatz.oddSteps x (n + peso n x) = peso n x := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [peso,iterar]
    specialize ih (T x)
    by_cases hp : x % 2 = 0
    · have se : Collatz.step x = T x := by simp [Collatz.step,T,hp]
      rw [hp,zero_add, Nat.succ_add, Collatz.after,Collatz.oddSteps,ite_eq_left hp,se]
      exact ih
    · have ho : x%2=1 := by omega
      have se : Collatz.step x = 3*x+1 := by simp [Collatz.step,hp]
      have hp' : (3*x+1)%2 = 0 := by omega
      have ee : Collatz.step (3*x+1) = T x := by simp [Collatz.step,T,hp,hp']
      rw [ho,show n.succ + (1+peso n (T x)) = (n+peso n (T x)).succ.succ by omega,
        Collatz.after,Collatz.oddSteps, ite_eq_right hp,se,Collatz.after,Collatz.oddSteps,
        ite_eq_left hp',ee,ih.1,ih.2,Nat.add_comm 1]
      exact ⟨rfl,rfl⟩

end ConexionCiclos

#print axioms ConexionCiclos.mismo
#print axioms ConexionCiclos.misma_cuenta
#print axioms ConexionCiclos.minimo
#print axioms ConexionCiclos.piso
#print axioms ConexionCiclos.clasico
