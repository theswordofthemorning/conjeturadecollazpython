import Pandas

namespace CargaFrontera

/-- Primer arribo abreviado a 1 con e divisiones y o pasos impares. -/
inductive Llega : ℕ → ℕ → ℕ → Prop where
  | uno : Llega 1 0 0
  | par {n e o : ℕ} (hn : 0 < n) (h : Llega n e o) : Llega (2*n) (e+1) o
  | impar {n y e o : ℕ} (hn : 1 < n) (hi : n%2=1) (hy : 2*y=3*n+1)
      (h : Llega y e o) : Llega n (e+1) (o+1)

theorem positivo {n e o : ℕ} (h : Llega n e o) : 0 < n := by
  cases h <;> omega

theorem doblados {n e o : ℕ} (h : Llega n e o) (j : ℕ) :
    Llega (2^j*n) (e+j) o := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have paso := Llega.par (positivo ih) ih
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc] using paso

def carga (e o : ℕ) : ℤ := (e : ℤ)-2*(o : ℤ)

theorem realizar {n e o : ℕ} (h : Llega n e o) (q : ℤ) (hq : carga e o ≤ q) :
    ∃ m d, Llega m d o ∧ carga d o = q := by
  let j := (q-carga e o).toNat
  refine ⟨2^j*n, e+j, doblados h j, ?_⟩
  have hj : (j : ℤ) = q - carga e o := Int.toNat_of_nonneg (by omega)
  unfold carga at *
  push_cast
  omega

/-- Identidad tras tomar logaritmos al producto finito.
    a=log 2, b=log 3, x=log n, r=log residuo. -/
theorem identidad (e o a b x r : ℝ) (h : e*a=o*b+x+r) :
    (e-2*o)*b = 2*x + 2*r - e*(2*a-b) := by
  linarith

theorem escala (d b : ℝ) (hd : d ≠ 0) (hb : b ≠ 0) :
    (d/b)^2 * (2*b^2/d^3) = 2/d := by field_simp

theorem deriva (inicial suma k promedio : ℝ) (h : suma ≤ k*promedio) :
    inicial+suma-2*k ≤ inicial+(promedio-2)*k := by nlinarith

/-- Eliminación de los dos estados impares intermedios, con A=2^e, B=2^f. -/
theorem dos_inversas (x w v A B : ℤ) (h : 3*w=A*x-1) (g : 3*v=B*w-1) :
    9*v=A*B*x-B-3 := by
  nlinarith [congrArg (fun t : ℤ => B*t) h]

theorem quinto_momento :
    (1000:ℕ)^5 < 2*871^5 ∧ 7*(1000:ℕ)^5 < 4*1119^5 := by decide

end CargaFrontera

#print axioms CargaFrontera.doblados
#print axioms CargaFrontera.realizar
#print axioms CargaFrontera.identidad
#print axioms CargaFrontera.escala
#print axioms CargaFrontera.deriva

#print axioms CargaFrontera.dos_inversas
#print axioms CargaFrontera.quinto_momento
