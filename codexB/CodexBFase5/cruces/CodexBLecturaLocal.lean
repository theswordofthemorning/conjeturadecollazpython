import CodexBMismoResto

/- Codex B · Se concede la identidad exacta de cada viajero de una
   franja y un resto cualquiera del índice. Dos entradas iguales
   para una regla local pueden exigir respuestas opuestas. -/
namespace CodexBLecturaLocal
open CodexBInterior CodexBMismoResto CodexBBalanceDoble CodexBFranjaPadres
open CodexBClaseComun CodexBVRepetidas CodexBImparEntreDos IgualdadIdentitaria
variable {m y x n z R M r : ℕ} {F Q : ℕ → Prop}

def Iguales (M R n z : ℕ) :=
  R<n ∧ R<z ∧ n%M=z%M ∧ ∀ j≤2*R, Identicos (n-R+j) (z-R+j)
def Lee (M R : ℕ) (F : ℕ → Prop) :=
  ∀ n z, Iguales M R n z → (F n ↔ F z)
def Error (F : ℕ → Prop) (m n : ℕ) :=
  ¬(F n ↔ Clase m (V n))

theorem parejas (v : n%M=z%M) (l : Franja (Clase m) R n) (q : Franja (Clase m) R z) :
    Iguales M R n z := by
  have ⟨u,a⟩ := l
  have ⟨w,b⟩ := q
  refine ⟨u,w,v,fun j k=>?_⟩
  exact identicos_trans (a _ (by omega) (by omega))
    (identicos_symm (b _ (by omega) (by omega)))

theorem si (h : Coherente m R M r True z) :
    z%M=r ∧ Franja (Clase m) R z ∧ Clase m (V z) := by
  rw [←CodexBMismoResto.impar]
  simpa only [Coherente,Franja,Grupo,iff_true] using h

theorem choque (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (k : 0<M)
    (R B : ℕ) (q : Raro Q) :
    ∃ n≥B, ∃ z>n, Iguales M R n z ∧ Franja (Clase m) R n ∧
      Franja (Clase m) R z ∧ ¬Clase m (V n) ∧ Clase m (V z) ∧ ¬Q n ∧ ¬Q z := by
  obtain ⟨n,l,⟨u,f⟩,d⟩ := mayores (CodexBInterior.ambos a b h R).1 q B
  obtain ⟨z,t,c,g⟩ := mayores (mismo a b h (Nat.mod_lt n k) R True) q (n+1)
  obtain ⟨r,e,i⟩ := si c
  exact ⟨n,l,z,t,parejas r.symm u e,u,e,fun v=>f ((CodexBMismoResto.impar n m).mpr v),i,d,g⟩

theorem falla (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (k : 0<M) (u : Lee M R F) :
    ¬Raro (Error F m) := by
  intro t
  obtain ⟨n,_,z,_,l,_,_,v,w,r,s⟩ := choque a b h k R 1 t
  unfold Error at r s
  exact v ((not_not.mp r).mp ((u n z l).mpr ((not_not.mp s).mpr w)))

theorem suficiente (a : 0<m) (k : 0<M) (u : Lee M R F) (l : Raro (Error F m)) :
    Collatz := by
  have g (x : ℕ) (p : 0<x) : Identicos m x := by
    by_contra h
    exact falla a p h k u l
  intro x p
  exact (llega_a_1_iff x).mpr (identicos_trans (identicos_symm (g x p)) (g 1 (by decide)))

theorem criterio (a : 0<m) (k : 0<M) (R : ℕ) :
    (∃ F, Lee M R F ∧ Raro (Error F m)) ↔ Collatz := by
  constructor
  · rintro ⟨F,u,l⟩
    exact suficiente a k u l
  intro h
  refine ⟨fun _=>True,fun _ _ _=>Iff.rfl,?_⟩
  have t : Raro (fun _=>False) := by unfold Raro CodexBPuentesV.coste;simp
  apply t.menor
  intro n l
  apply l
  exact iff_of_true trivial (identicos_trans ((llega_a_1_iff _).mp (h (V n) (by unfold V;omega)))
    (identicos_symm ((llega_a_1_iff _).mp (h m a))))

end CodexBLecturaLocal
#print axioms CodexBLecturaLocal.choque
#print axioms CodexBLecturaLocal.falla
#print axioms CodexBLecturaLocal.criterio
