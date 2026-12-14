/- T abreviado. El mayor puede esperar, el menor tiene un presupuesto J.
   reloj_menor.py genera las 96 instancias con datos enteros. -/
import MapaFamilias
namespace RelojMenor
open Salidas Copa TresUnos MapaFamilias

def Reune (r k J : Nat) : Prop :=
  ∃ l i j, l < k ∧ j ≤ J ∧ iterar i (familia r k) = iterar j (familia r l)

def Basta (r J : Nat) : Prop :=
  ∀ k, 0 < k → Llega (familia r k) → Reune r k J

def Optimo (r J : Nat) : Prop :=
  Basta r J ∧ ∀ d, Basta r d → J ≤ d

theorem pasa_ocho {x i : Nat} (h : iterar i x = 1)
    (a : x ≠ 1) (b : x ≠ 2) (c : x ≠ 4) : ∃ j, iterar j x = 8 := by
  induction i generalizing x with
  | zero => exact False.elim (a h)
  | succ i ih =>
    by_cases h8 : x = 8
    · exact ⟨0,h8⟩
    obtain ⟨j,hj⟩ := ih (x := T x) h (by unfold T; split <;> omega)
      (by unfold T; split <;> omega) (by unfold T; split <;> omega)
    exact ⟨j+1,hj⟩

def Iniciales (r J : Nat) : Nat → Prop
  | 0 => True
  | k+1 => Reune r (k+1) J ∧ Iniciales r J k

theorem iniciales {r J e : Nat} (h : Iniciales r J e) (k : Nat)
    (hk : 0 < k) (he : k ≤ e) : Reune r k J := by
  induction e with
  | zero => omega
  | succ e ih =>
    rw [Iniciales] at h
    by_cases p : k = e+1
    · exact p.symm ▸ h.1
    exact ih h.2 (by omega)

theorem cota {r J e j : Nat} (hb : Iniciales r J e) (hj : j ≤ J)
    (he : iterar j (familia r e) ∈ [8,4,2,1]) : Basta r J := by
  rintro k hk ⟨i,hi⟩
  by_cases p : k ≤ e
  · exact iniciales hb k hk p
  have ha : 8 < familia r k := by unfold familia; omega
  obtain ⟨t,ht⟩ := pasa_ocho hi (by omega) (by omega) (by omega)
  have hw : ∃ s, iterar s 8 = iterar j (familia r e) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  obtain ⟨s,hs⟩ := hw
  exact ⟨e,t+s,j,by omega,hj,by rw [sumar,ht,hs]⟩

def recorrido : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, x => x :: recorrido t (T x)

theorem dentro {x t i : Nat} (h : i < t) : iterar i x ∈ recorrido t x := by
  induction t generalizing x i with
  | zero => omega
  | succ t ih =>
    rw [recorrido,List.mem_cons]
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr (ih (x:=T x) (by omega))

theorem ciclo (i : Nat) : iterar i 1 = 1 ∨ iterar i 1 = 2 := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [sumar]
    rcases ih with h|h <;> rw [h] <;> decide

theorem cerrado {x t : Nat} (h : iterar t x = 1) (i : Nat) :
    iterar i x ∈ recorrido (t+2) x := by
  by_cases hi : i < t
  · exact dentro (by omega)
  rw [← Nat.add_sub_of_le (show t ≤ i by omega), sumar, h]
  rcases ciclo (i-t) with a|a
  · rw [a,← h]; exact dentro (by omega)
  · have h2 : iterar (t+1) x = 2 := by rw [sumar,h]; rfl
    rw [a,← h2]; exact dentro (by omega)

def separado (r k J t : Nat) : Bool :=
  let xs := recorrido (t+2) (familia r k)
  (List.range k).all fun l =>
    (recorrido J (familia r l)).all fun y => !xs.contains y

theorem exacto {r J k t : Nat} (hb : Basta r J) (hk : 0 < k)
    (ht : iterar t (familia r k) = 1) (hs : separado r k J t = true) :
    Optimo r J := by
  refine ⟨hb,?_⟩
  intro d hd
  obtain ⟨l,i,j,hl,hj,h⟩ := hd k hk ⟨t,ht⟩
  apply Nat.le_of_not_gt
  intro hp
  simp only [separado,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at hs
  have h1 := hs l hl _ (dentro (x:=familia r l) (i:=j) (by omega))
  have h2 := cerrado ht i
  rw [h, ← List.contains_iff_mem, h1] at h2
  contradiction

def Corto (r J k h : Nat) : Prop :=
  ∃ l i j, l < k ∧ i ≤ h ∧ j ≤ J ∧ iterar i (familia r k) = iterar j (familia r l)

theorem criterio_lista (r J : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) (mapa : Mapa)
    (hb : Basta r J) (plazo : Nat → Nat) :
    Collatz ↔ ∀ k, 0 < k → ¬ Corto r J k (plazo (familia r k)) → Reune r k J := by
  constructor
  · intro h k hk _
    exact hb k hk (h _ (by unfold familia; omega))
  intro h
  apply de_ancla r hr hs mapa
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k; exact ⟨0,0,rfl⟩
    have hw : Reune r k J := by
      by_cases hw : Corto r J k (plazo (familia r k))
      · obtain ⟨l,i,j,hl,_,hj,he⟩ := hw
        exact ⟨l,i,j,hl,hj,he⟩
      exact h k (by omega) hw
    obtain ⟨l,i,j,hl,_,he⟩ := hw
    exact trans (y:=familia r l) ⟨i,j,he⟩ (ih l hl)

end RelojMenor
#print axioms RelojMenor.cota
#print axioms RelojMenor.exacto
#print axioms RelojMenor.criterio_lista
