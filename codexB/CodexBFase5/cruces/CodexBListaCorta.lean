import CodexBUnionCorta

/- Codex B · Una lista se corta en cualquier posición y conserva
   exactamente la misma pareja en sus extremos. Las etiquetas
   se pueden repetir, y cada enlace elige su propio coste. -/
namespace CodexBListaCorta
open CodexBFichaCorta CodexBUnionCorta CodexBArranque CodexBNudoDeV
open CodexBAjusteEnlace
attribute [local irreducible] QuinceMenos.pendientes
variable {r s t x y z u v a b c e : ℕ} {R : Regla} {L J : List ℕ} {f g : Ficha}

def viaje (R : Regla) (s : ℕ) : ℕ → List ℕ → Ficha
  | r,[] => R.elige r s
  | r,t::L => une (R.elige r t) (viaje R s t L)

theorem cualquier_lista (R : Regla) (p : Padre r) (q : Padre s) (h : ∀ t∈L, Padre t) :
    Cadena r s (viaje R s r L) := by
  induction L generalizing r with
  | nil => rw [viaje];exact base (R.correcta p q)
  | cons t l ih =>
    have a := h t (by simp)
    rw [viaje]
    exact compuesta (R.correcta p a) (ih a (fun y e=>h y (by simp [e])))

theorem asociativa (f g h : Ficha) : une (une f g) h=une f (une g h) := by
  unfold une
  simp only [add_assoc,Ficha.mk.injEq,true_and]
  funext x y
  apply propext
  constructor
  · rintro ⟨z,⟨w,u,v⟩,t⟩
    exact ⟨w,u,z,v,t⟩
  rintro ⟨z,u,w,v,t⟩
  exact ⟨w,⟨z,u,v⟩,t⟩

theorem parte (R : Regla) (r t s : ℕ) (L J : List ℕ) :
    viaje R s r (L++t::J)=une (viaje R t r L) (viaje R s t J) := by
  induction L generalizing r with
  | nil => simp only [List.nil_append,viaje]
  | cons k w ih =>
    simp only [List.cons_append,viaje,ih,asociativa]

theorem en_medio (h : (viaje R s r (L++t::J)).relacion x y) :
    ∃ z, (viaje R t r L).relacion x z ∧ (viaje R s t J).relacion z y := by
  rw [parte] at h
  exact h

theorem desde (p : Cadena r s f) (q : Exacta r s f u v) (i : ℕ) :
    (∃ y, f.relacion (P r i) y) ↔ i%2^f.bits=u := by
  constructor
  · rintro ⟨y,h⟩
    rw [origen (p.padres h).2] at h
    obtain ⟨n,l,_⟩ := (q.2.2 _ _).mp h
    rw [l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.1]
  intro h
  have e := fila q (i/2^f.bits)
  rw [←h,Nat.mod_add_div] at e
  exact ⟨_,e⟩

theorem hasta (p : Cadena r s f) (q : Exacta r s f u v) (j : ℕ) :
    (∃ x, f.relacion x (P s j)) ↔ j%3^f.tritos=v := by
  constructor
  · rintro ⟨x,h⟩
    rw [origen (p.padres h).1] at h
    obtain ⟨n,_,l⟩ := (q.2.2 _ _).mp h
    rw [l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.2.1]
  intro h
  have e := fila q (j/3^f.tritos)
  rw [←h,Nat.mod_add_div] at e
  exact ⟨_,e⟩

theorem pasa (p : Exacta r s (une f g) u v) (l : Exacta r t f a b) (d : Exacta t s g c e) :
    ∃ m<2^g.bits*3^f.tritos, ∀ n,
      f.relacion (P r (u+2^(f.bits+g.bits)*n)) (P t (m+2^g.bits*3^f.tritos*n)) ∧
      g.relacion (P t (m+2^g.bits*3^f.tritos*n)) (P s (v+3^(f.tritos+g.tritos)*n)) := by
  obtain ⟨i,ui,j,uj,h⟩ := rectangulo (Nat.Coprime.pow _ _ (by decide))
    (by positivity) (by positivity) l.2.1 d.1
  have w := fila l i
  rw [h] at w
  obtain ⟨n0,u0,v0⟩ := (p.2.2 _ _).mp ⟨_,w,fila d j⟩
  have ua : a+2^f.bits*i=u := by
    have q : a+2^f.bits*i<2^(une f g).bits := by
      rw [une];dsimp only;rw [pow_add]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ ui)
      have := l.1
      rw [Nat.mul_succ];omega
    rw [←Nat.mod_eq_of_lt q,u0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1]
  have ve : e+3^g.tritos*j=v := by
    have q : e+3^g.tritos*j<3^(une f g).tritos := by
      rw [une];dsimp only;rw [add_comm f.tritos,pow_add]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ uj)
      have := d.2.1
      rw [Nat.mul_succ];omega
    rw [←Nat.mod_eq_of_lt q,v0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.1]
  refine ⟨c+2^g.bits*j,?_,fun n=>?_⟩
  · apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ uj)
    have := d.1
    rw [Nat.mul_succ];omega
  constructor
  · rw [←ua,←h,pow_add,
        show a+2^f.bits*i+2^f.bits*2^g.bits*n=a+2^f.bits*(i+2^g.bits*n) by ring,
        show b+3^f.tritos*i+2^g.bits*3^f.tritos*n=b+3^f.tritos*(i+2^g.bits*n) by ring]
    exact fila l _
  rw [←ve,pow_add,
      show c+2^g.bits*j+2^g.bits*3^f.tritos*n=c+2^g.bits*(j+3^f.tritos*n) by ring,
      show e+3^g.tritos*j+3^f.tritos*3^g.tritos*n=e+3^g.tritos*(j+3^f.tritos*n) by ring]
  exact fila d _

end CodexBListaCorta
#print axioms CodexBListaCorta.cualquier_lista
#print axioms CodexBListaCorta.parte
#print axioms CodexBListaCorta.en_medio
#print axioms CodexBListaCorta.desde
#print axioms CodexBListaCorta.hasta
#print axioms CodexBListaCorta.pasa
