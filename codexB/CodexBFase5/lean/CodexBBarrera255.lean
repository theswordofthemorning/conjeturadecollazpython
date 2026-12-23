import CodexBUnaPrecio
import CodexBPrecio27

/- Codex B · Por debajo de 255, el único sitio mayor que 4266
   que se puede alcanzar es 4616. Se verifica un descenso corto
   por origen y se encadena por inducción, con relojes libres. -/
namespace CodexBBarrera255
open Salidas Reinicios CodexBControles CodexBPrimerExceso CodexBFranja
open CodexBRecordPrecio CodexBCabezaRecord CodexBUnaPrecio
variable {x z a b P k n : ℕ}

def prueba (a b P : ℕ) : ℕ → ℕ → Bool
  | 0, z => decide (z≤2 ∨ z<a)
  | k+1, z => if z≤2 ∨ z<a then true else
    decide (z≤b ∨ z=P) && prueba a b P k (T z)

theorem valida (l : 2≤b) (t : ∀ y<a, ∀ i, iterar i y≤b ∨ iterar i y=P)
    (h : prueba a b P k z=true) (n : ℕ) : iterar n z≤b ∨ iterar n z=P := by
  induction k generalizing z n with
  | zero =>
    have j : z≤2 ∨ z<a := of_decide_eq_true h
    exact j.elim (fun g=>.inl ((pequeño g n).trans l)) (fun g=>t z g n)
  | succ k ih =>
    by_cases d : z≤2 ∨ z<a
    · exact d.elim (fun g=>.inl ((pequeño g n).trans l)) (fun g=>t z g n)
    rw [prueba,ite_eq_right d,Bool.and_eq_true] at h
    cases n with
    | zero => exact of_decide_eq_true h.1
    | succ i => exact ih h.2 i

theorem completa (l : 2≤b) {U : ℕ}
    (q : ∀ y : Fin U, prueba y.val b P k y.val=true) :
    ∀ x<U, ∀ i, iterar i x≤b ∨ iterar i x=P := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro s i
    exact valida l (fun y g=>ih y g (g.trans s)) (q ⟨x,s⟩) i

set_option maxHeartbeats 3000000

theorem ventana (l : x<255) (i : ℕ) : iterar i x≤4266 ∨ iterar i x=4616 :=
  completa (k:=59) (by decide) (by decide +kernel) x l i

theorem chica (l : x<27) (i : ℕ) : iterar i x≤80 :=
  (completa (k:=59) (P:=80) (by decide) (by decide +kernel) x l i).elim id Eq.le

theorem h27 : iterar 45 27=4616 ∧ peso 45 27=33 := by decide +kernel
theorem h255 : iterar 7 255=4373 ∧ peso 7 255=7 := by decide +kernel

theorem manda27 : Dirige 27 45 := by
  apply directo (by decide)
  · unfold Record Mayor
    decide +kernel
  exact fun h=>CodexBPrecio27.nunca (CodexBPrecioTecho.prolonga h (by decide))

theorem jefe255 : Fisico 4373 255 := by
  have r := CodexBTestigoPrecio.maximo h255.2 (by decide)
  have s := CodexBArbolCima.fin (llega (by decide : 0<255) r (b:=4372) h255.1)
  refine ⟨by decide,by decide,s,?_⟩
  intro z _ h g
  obtain ⟨i,f,_⟩ := hasta g
  have := ventana h i
  omega

theorem manda255 : Dirige 255 7 := impares jefe255 h255.1 (by decide) h255.2 (by decide)

end CodexBBarrera255

#print axioms CodexBBarrera255.ventana
#print axioms CodexBBarrera255.chica
#print axioms CodexBBarrera255.manda27
#print axioms CodexBBarrera255.manda255

