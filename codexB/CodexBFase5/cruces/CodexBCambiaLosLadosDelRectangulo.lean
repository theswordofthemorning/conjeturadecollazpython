import CodexBPrimerasPosicionesDeUnTexto

/- Codex B · R271. El texto leído tiene longitud N+K.
   Si hay a lo sumo t ventanas diferentes de ancho K,
   con t≤K y t≤N, hay un par de palabras iguales de
   longitud N+K-t entre los t+1 primeros inicios. -/
namespace CodexBCambiaLosLadosDelRectangulo
open Finset Classical
open CodexBPrimerasPosicionesDeUnTexto
variable {α : Type*} {s : ℕ → α} {i j K N n m t : ℕ}
set_option maxHeartbeats 1650000

theorem izquierda (h : Nueva s K (i+1)) : Nueva s (K+1) i := by
  intro j t g
  exact h _ (by omega : j+1 < i+1) (mueve g (by omega))

theorem desplaza (h : cuenta s (K+1) N≤t) (a : t≤N) : cuenta s K (N+1)≤t := by
  obtain ⟨i,r,l,b,e⟩ := falta h a
  have otro (u : ℕ) (g : u∈primeras s K (N+1)) : u≠r := by
    rintro rfl
    exact (mem.mp g).2 i l (recorta e (by omega))
  let f (u : ℕ) := if u<r then u else u-1
  have dentro : Set.MapsTo f (↑(primeras s K (N+1))) (↑(primeras s (K+1) N)) := by
    intro u g
    have y := otro u g
    obtain ⟨t,w⟩ := mem.mp g
    apply mem.mpr
    unfold f
    split
    · exact ⟨by omega,alarga w (by omega)⟩
    exact ⟨by omega,izquierda (by rw [Nat.sub_add_cancel (by omega)];exact w)⟩
  have unico : Set.InjOn f (↑(primeras s K (N+1))) := by
    intro u g v c q
    have := otro u g
    have := otro v c
    unfold f at q
    split_ifs at q <;> omega
  exact (card_le_card_of_injOn f dentro unico).trans h

theorem reduce (a : t≤N) (h : cuenta s (t+n) N≤t) : cuenta s t (N+n)≤t := by
  induction n generalizing N with
  | zero => exact h
  | succ n ih =>
    rw [show N+n.succ=N+1+n by omega]
    exact ih (by omega) (desplaza h a)

theorem minimo (h : cuenta s K N≤K) :
    ∃ k<K, cuenta s (k+1) N≤k+1 ∧ cuenta s (k+1) N≤cuenta s k N := by
  have v : ∃ m, cuenta s m N≤m := ⟨K,h⟩
  have l := Nat.find_min' v h
  have t := Nat.find_spec v
  have a := al_menos_una s (Nat.find v) N
  have r : Nat.find v-1<Nat.find v := by omega
  have u := Nat.find_min v r
  refine ⟨Nat.find v-1,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  omega

theorem hasta (h : cuenta s (K+1) N≤cuenta s K N)
    (a : i<j) (b : j≤K+1) (c : j≤N) (e : Igual s i j (K+1)) : Igual s i j N := by
  have v (u : ℕ) (t : j+u≤N) : Igual s (i+u) (j+u) (K+1) := by
    induction u with
    | zero => exact e
    | succ u ih =>
      apply prolonga h (by omega) t
      rw [←add_assoc,←add_assoc]
      exact mueve (ih (by omega)) (by omega)
  intro z l
  have g := v (z-K) (by omega) (z-(z-K)) (by omega)
  rwa [add_assoc,add_assoc,show z-K+(z-(z-K))=z by omega] at g

theorem ancho (a : K≤N) (h : cuenta s K N≤K) :
    ∃ i j, i<j ∧ j≤K ∧ Igual s i j N := by
  obtain ⟨k,l,t,g⟩ := minimo h
  obtain ⟨i,j,r,b,e⟩ := falta t (by omega)
  exact ⟨i,j,r,by omega,hasta g r b (by omega) e⟩

theorem distintos (a : t≤N) (u : t≤K) (h : cuenta s K N≤t) :
    ∃ i j, i<j ∧ j≤t ∧ Igual s i j (N+K-t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [show N+(t+n)-t=N+n by omega]
  exact ancho (by omega) (reduce a h)

end CodexBCambiaLosLadosDelRectangulo
#print axioms CodexBCambiaLosLadosDelRectangulo.izquierda
#print axioms CodexBCambiaLosLadosDelRectangulo.desplaza
#print axioms CodexBCambiaLosLadosDelRectangulo.reduce
#print axioms CodexBCambiaLosLadosDelRectangulo.minimo
#print axioms CodexBCambiaLosLadosDelRectangulo.hasta
#print axioms CodexBCambiaLosLadosDelRectangulo.ancho
#print axioms CodexBCambiaLosLadosDelRectangulo.distintos

