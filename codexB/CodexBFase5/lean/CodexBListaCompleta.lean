import CodexBComponenteAbierta

/- Codex B · Mínimo de cada componente al corte finito, incluidas
   las que ya quedaron encerradas. La lista se puede calcular. -/
namespace CodexBListaCompleta
open Salidas CodexBPrimerExceso CodexBComponente CodexBPotencialCaja
open CodexBIdentidad Finset
variable {b c x y z : ℕ}

theorem corta (w : Ruta b x y) : ∃ i<b+2, iterar i x=y ∧ Dentro b i x := by
  obtain ⟨d,e,t⟩ := w
  have v : hits y x := ⟨d,e⟩
  let i := Nat.find v
  have l : i≤d := Nat.find_min' v e
  have g : iterar i x=y := Nat.find_spec v
  have h : ∀ j< i, iterar j x≠y := fun j u=>Nat.find_min v u
  have r {a n : ℕ} (q : a<n) (f : n< i) (m : iterar a x=iterar n x) : False := by
    apply h (a+(i-n)) (by omega)
    rw [sumar,m,←sumar,Nat.add_sub_of_le f.le,g]
  have u := card_le_card_of_injOn (s:=range i) (t:=range (b+1)) (fun j=>iterar j x)
    (fun j a=>mem_range.mpr (Nat.lt_succ_of_le (t j ((mem_range.mp a).le.trans l))))
    (by
      intro a q n s k
      rcases lt_trichotomy a n with j|j|j
      · exact (r j (mem_range.mp s) k).elim
      · exact j
      exact (r j (mem_range.mp q) k.symm).elim)
  rw [card_range,card_range] at u
  exact ⟨i,by omega,g,fun _ q=>t _ (q.trans l)⟩

instance ruta_dec (b x y : ℕ) : Decidable (Ruta b x y) := by
  have h : Ruta b x y ↔ ∃ i<b+2, iterar i x=y ∧ Dentro b i x :=
    ⟨corta,fun ⟨i,_,w⟩=>⟨i,w⟩⟩
  unfold Dentro at h
  exact decidable_of_iff _ h.symm

instance une_dec (b x y : ℕ) : Decidable (Une b x y) := by
  have h : Une b x y ↔ ∃ z<b+1, Ruta b x z ∧ Ruta b y z :=
    ⟨fun ⟨z,r,s⟩=>⟨z,Nat.lt_succ_of_le r.lados.2,r,s⟩,fun ⟨z,_,t⟩=>⟨z,t⟩⟩
  exact decidable_of_iff _ h.symm

instance libre_dec (b x : ℕ) : Decidable (Libre b x) := by
  have h : Libre b x ↔ 0<x ∧ x≤b ∧ ∀ y<x, 0<y → ¬Une b x y :=
    ⟨fun g=>⟨g.1,g.2.1,fun y l p=>g.2.2 y p l⟩,
      fun g=>⟨g.1,g.2.1,fun y p l=>g.2.2 y l p⟩⟩
  exact decidable_of_iff _ h.symm

def lista (b : ℕ) := (range (b+1)).filter (Libre b)

theorem mem : x∈lista b ↔ Libre b x := by
  simp only [lista,mem_filter,mem_range]
  exact ⟨And.right,fun h=>⟨Nat.lt_succ_of_le h.2.1,h⟩⟩

theorem compara (h : Libre b x) (p : 0<y) (e : Une b x y) : x≤y :=
  le_of_not_gt (fun q=>h.2.2 _ p q e)

theorem unico (h : Libre b x) (g : Libre b y) (e : Une b x y) : x=y :=
  le_antisymm (compara h g.1 e) (compara g h.1 e.sim)

theorem existe (p : 0<x) (l : x≤b) : ∃ y, Libre b y ∧ Une b y x := by
  have a : ∃ y, 0<y ∧ Une b y x := ⟨x,p,.refl l⟩
  obtain ⟨g,h⟩ := Nat.find_spec a
  refine ⟨_,⟨g,h.lados.1,?_⟩,h⟩
  intro z q r u
  exact Nat.find_min a r ⟨q,u.sim.trans h⟩

theorem hay (h : 0<x ∧ x≤b) : ∃ y, 0<y ∧ Une b y x := ⟨x,h.1,.refl h.2⟩

def raiz (b x : ℕ) := if h : 0<x ∧ x≤b then Nat.find (hay h) else 0

theorem datos (p : 0<x) (l : x≤b) : Libre b (raiz b x) ∧ Une b (raiz b x) x := by
  have h := hay (show 0<x ∧ x≤b from ⟨p,l⟩)
  rw [raiz,dite_eq_left (show 0<x ∧ x≤b from ⟨p,l⟩)]
  obtain ⟨g,t⟩ := Nat.find_spec h
  refine ⟨⟨g,t.lados.1,?_⟩,t⟩
  intro z q r u
  exact Nat.find_min h r ⟨q,u.sim.trans t⟩

theorem agrupa (p : 0<x) (l : x≤b) (u : b≤c) :
    raiz c (raiz b x)=raiz c x := by
  obtain ⟨r,s⟩ := datos p l
  obtain ⟨g,h⟩ := datos p (l.trans u)
  obtain ⟨v,w⟩ := datos r.1 (r.2.1.trans u)
  exact unico v g ((w.trans (s.abre u)).trans h.sim)

theorem decrece (p : 0<x) (l : x≤b) (u : b≤c) : raiz c x≤raiz b x := by
  obtain ⟨r,s⟩ := datos p l
  obtain ⟨g,h⟩ := datos p (l.trans u)
  exact compara g r.1 (h.trans (s.abre u).sim)

end CodexBListaCompleta

#print axioms CodexBListaCompleta.corta
#print axioms CodexBListaCompleta.existe
#print axioms CodexBListaCompleta.datos
#print axioms CodexBListaCompleta.agrupa
#print axioms CodexBListaCompleta.decrece
