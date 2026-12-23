import CodexBParejasTresCuatro

/- Codex B · El coste de ver la sincronía en las parejas 3 a 4.
   Con índice positivo, la primera cita horizontal coincide con la
   entrada de la segunda rama en el ciclo corto. -/
namespace CodexBMuroDeLasParejas
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (continua)
open CodexBParejasTresCuatro (par otro base alinea dos)
open CodexBCartografia (anota marca)
attribute [local irreducible] Salidas.T iterar peso
variable {a d M n i x y z : ℕ}

theorem primera (l : 0<M) (m : 0<n) (a d : ℕ) :
    iterar d (par a (2^d*M) n) < iterar d (otro a (2^d*M) n) ∧
    2 < iterar d (otro a (2^d*M) n) := by
  have h (c : ℕ) : iterar d (a+c*(2^d*M)*n) = iterar d a+c*(3^peso d a*M*n) := by
    rw [show a+c*(2^d*M)*n=a+2^d*(c*M*n) by ring,(alzar _ _ _).1];ring
  have t : 0<3^peso d a*M*n := by positivity
  unfold par otro
  rw [h,h]
  omega

theorem limite (e : anota y (d+2) x d (2,1)) (f : iterar d x < iterar d y)
    (g : 2 < iterar d y) (h : 0<y) (i : ℕ) :
    (iterar i x = iterar i y ↔ iterar i y≤2) ∧
    (iterar i x = iterar i y → peso i x=peso i y) := by
  by_cases l : i≤d
  · have u : iterar i x≠iterar i y := by
      intro v
      have w := continua v (d-i)
      rw [Nat.add_sub_of_le l] at w
      exact f.ne w
    have v : ¬iterar i y≤2 := fun r=>g.not_ge (CodexBSumidero159.cola r l)
    exact ⟨iff_of_false u v,fun r=>False.elim (u r)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge l)
  have w := CodexBCartografia.estira e j
  rw [show d+2+j=d+j+2 by omega] at w
  obtain ⟨r,s⟩ := w
  rw [sumar] at r
  have p := CodexBCopiasEnProgresion.positivo h (d+j)
  have c : iterar (d+j) x = iterar (d+j) y → iterar (d+j) y=1 ∨ iterar (d+j) y=2 :=
    fun v=>CodexBBorrarDosFechas.dos p (r.trans v)
  refine ⟨⟨fun v=>by have := c v;omega,fun t=>r.symm.trans ?_⟩,?_⟩
  · simpa using (dos (show iterar (d+j) y=1 ∨ iterar (d+j) y=2 by omega) 0).1
  intro v
  have k := congrArg Prod.snd s
  have u : peso 2 (iterar (d+j) y)=1 := by simpa using (dos (c v) 0).2
  simp only [Prod.snd_sub,marca,Cota.sumaPeso (d+j) 2 y,u] at k
  omega

theorem exacto (p : base a d) (l : 0<M) (m : 0<n) (i : ℕ) :
    let x := par a (2^d*M) n
    let y := otro a (2^d*M) n
    (iterar i x = iterar i y ↔ iterar i y≤2) ∧
    (iterar i x = iterar i y → peso i x=peso i y) :=
  limite (alinea p M n) (primera l m a d).1 (primera l m a d).2
    (by unfold otro;positivity) i

end CodexBMuroDeLasParejas
#print axioms CodexBMuroDeLasParejas.primera
#print axioms CodexBMuroDeLasParejas.limite
#print axioms CodexBMuroDeLasParejas.exacto
