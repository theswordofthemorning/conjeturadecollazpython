import CodexBPesoArbol

/- Codex B · Si el desplazamiento tiene un trito más que el peso
   máximo del árbol original, no nacen ramas. No hay hipótesis sobre
   el tamaño de la cima frente a la profundidad del árbol. -/
namespace CodexBProyectaArbol
open Salidas Reinicios CodexBArbolCima CodexBTraslado CodexBPesoArbol
variable {b i x u t W K : ℕ}

theorem parte (b x i : ℕ) :
    Llega b (i+1) x ↔ x≤b ∧ Llega b i (T x) := by
  refine ⟨fun u=>⟨u.2 0 (by omega),fin_mas u⟩,?_⟩
  rintro ⟨q,w⟩
  refine ⟨w.1,fun j h=>?_⟩
  cases j with
  | zero => exact q
  | succ j => exact w.2 j (by omega)

theorem vuelve (a : iterar i x=b+1) (l : peso i x≤K)
    (g : x+paso K i x*t≤b+3^K*t) : x≤b := by
  by_contra! h
  have e := BasesPadres.cota i x
  rw [a] at e
  have q : 3^peso i x≤2^i := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (3^peso i x) h).trans e) (by omega : 0<b+1)
  have s : 3^K≤paso K i x := calc
    _ = 3^peso i x*3^(K-peso i x) := by rw [←pow_add,Nat.add_sub_of_le l]
    _ ≤ _ := Nat.mul_le_mul_right _ q
  have := Nat.mul_le_mul_right t s
  omega

theorem recorta (a : iterar i x=b+1) (l : peso i x≤K)
    (g : Llega (b+3^K*t) i (x+paso K i x*t)) : Llega b i x := by
  induction i generalizing x with
  | zero => exact ⟨a,by simp⟩
  | succ i ih =>
    rw [parte,un_paso l] at g
    exact (parte _ _ _).mpr ⟨vuelve a l g.1,ih (x:=T x) a (by rw [peso] at l;omega) g.2⟩

theorem resta (l : peso i u≤K) (g : Llega (b+3^K*t) i u) :
    ∃ x, Llega b i x ∧ u=x+paso K i x*t ∧ peso i u=peso i x := by
  have e := g.1
  rw [add_right_comm] at e
  have m : 3^peso i u*(3^(K-peso i u)*t)=3^K*t := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l]
  obtain ⟨x,_,r,w,q⟩ := CodexBLlegadaAcotada.resta (by omega : 0<b+1) e m
  rw [←mul_assoc,w] at r
  change u=x+paso K i x*t at r
  exact ⟨x,recorta q (w ▸ l) (r ▸ g),r,w⟩

theorem proyecta (a : Acota b W) (h : W<K) (g : Llega (b+3^K*t) i u) :
    ∃ x, Llega b i x ∧ u=x+paso K i x*t ∧ peso i u=peso i x := by
  induction i generalizing u with
  | zero => exact resta (by simp [peso]) g
  | succ i ih =>
    obtain ⟨x,r,_,w⟩ := ih (fin_mas g)
    have := a r
    exact resta (by rw [peso];omega) g

theorem repite (a : Acota b W) (h : W<K) (t : ℕ) : Acota (b+3^K*t) W := by
  intro y j g
  obtain ⟨x,r,_,w⟩ := proyecta a h g
  exact w ▸ a r

end CodexBProyectaArbol

#print axioms CodexBProyectaArbol.recorta
#print axioms CodexBProyectaArbol.proyecta
#print axioms CodexBProyectaArbol.repite
