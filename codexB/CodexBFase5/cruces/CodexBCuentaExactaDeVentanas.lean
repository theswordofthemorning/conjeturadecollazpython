import CodexBCambiaLosLadosDelRectangulo

/- Codex B · R272. Hay a lo sumo t palabras observadas de
   longitud K si y sólo si entre los t+1 primeros inicios
   coinciden dos colas durante N+K-t símbolos. -/
namespace CodexBCuentaExactaDeVentanas
open Finset Classical
open CodexBPrimerasPosicionesDeUnTexto
open CodexBCambiaLosLadosDelRectangulo (distintos)
variable {α : Type*} {s : ℕ → α} {i j K N n t : ℕ}
set_option maxHeartbeats 1450000

theorem vacio (a : t≤N) (b : i<j) (g : Igual s i j (N+K-t)) {r : ℕ}
    (v : r∈primeras s K N) : r<j ∨ j+(N-t)<r := by
  by_contra! h
  apply (mem.mp v).2 (i+(r-j)) (by omega)
  have f := mueve g (show r-j+K≤N+K-t by omega)
  rwa [Nat.add_sub_of_le h.1] at f

theorem regreso (a : t≤N) (b : i<j) (c : j≤t) (g : Igual s i j (N+K-t)) :
    cuenta s K N≤t := by
  let f (r : ℕ) := if r<j then r else r-(N-t+1)
  have v : Set.MapsTo f (↑(primeras s K N)) (↑(range t)) := by
    intro r h
    have z := vacio a b g h
    have u := (mem.mp h).1
    apply mem_range.mpr
    unfold f
    split <;> omega
  have l : Set.InjOn f (↑(primeras s K N)) := by
    intro x p y q e
    have h := vacio a b g p
    have w := vacio a b g q
    unfold f at e
    split_ifs at e <;> omega
  exact (card_le_card_of_injOn f v l).trans_eq (card_range _)

theorem exacta (a : t≤N) (l : t≤K) :
    cuenta s K N≤t ↔ ∃ i j, i<j ∧ j≤t ∧ Igual s i j (N+K-t) :=
  ⟨distintos a l,fun ⟨_,_,b,c,g⟩=>regreso a b c g⟩

theorem dos_lecturas (a : t≤N) (l : t≤K) :
    cuenta s K N≤t ↔ cuenta s (N+K-t) t≤t := by
  rw [exacta a l,exacta le_rfl (show t≤N+K-t by omega),
    show t+(N+K-t)-t=N+K-t by omega]

theorem simetria (a : t≤N) (l : t≤K) :
    cuenta s K N≤t ↔ cuenta s N K≤t := by
  rw [exacta a l,exacta l a,add_comm N K]

theorem pocos (s : ℕ → α) (l : N<t) (K : ℕ) : cuenta s K N≤t := by
  have v := card_filter_le (range (N+1)) (Nueva s K)
  rw [card_range] at v
  exact v.trans l

theorem completa (l : t≤K) :
    cuenta s K N≤t ↔ N<t ∨ ∃ i j, i<j ∧ j≤t ∧ Igual s i j (N+K-t) := by
  rcases lt_or_ge N t with v|v
  · exact ⟨fun _=>Or.inl v,fun _=>pocos _ v _⟩
  rw [exacta v l,or_iff_right (by omega : ¬N<t)]

end CodexBCuentaExactaDeVentanas
#print axioms CodexBCuentaExactaDeVentanas.vacio
#print axioms CodexBCuentaExactaDeVentanas.regreso
#print axioms CodexBCuentaExactaDeVentanas.exacta
#print axioms CodexBCuentaExactaDeVentanas.dos_lecturas
#print axioms CodexBCuentaExactaDeVentanas.simetria
#print axioms CodexBCuentaExactaDeVentanas.completa

