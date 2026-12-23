import CodexBListaLibre

/- Codex B · Para un número de enlaces fijo la lista se recupera
   a partir de uno solo de los extremos. Para longitudes distintas
   se recupera el prefijo o el sufijo correspondiente. -/
namespace CodexBLecturaDeLista
open CodexBArranque CodexBNudoDeV CodexBListaLibre
attribute [local irreducible] QuinceMenos.pendientes
variable {x y z u r s f t i : ℕ} {L J : List ℕ}

theorem extremos (p : Tira s r L x y) : En r x ∧ En s y := by
  induction L generalizing r x with
  | nil => rw [Tira] at p;exact ⟨p.1,p.2.1⟩
  | cons t l ih =>
    rw [Tira] at p
    obtain ⟨v,a,b⟩ := p
    exact ⟨a.1,(ih b).2⟩

theorem directa (p : Tira s r L x y) (q : Tira f t J x z) (l : L.length=J.length) :
    r=t ∧ L=J ∧ s=f ∧ y=z := by
  have a := (extremos p).1.2.symm.trans (extremos q).1.2
  refine ⟨a,?_⟩
  clear a
  induction L generalizing r t x J with
  | nil =>
    have h : J=[] := List.eq_nil_of_length_eq_zero l.symm
    subst J
    rw [Tira] at p q
    exact ⟨rfl,adelante p q⟩
  | cons u k ih =>
    cases J with
    | nil => simp at l
    | cons v j =>
      rw [Tira] at p q
      obtain ⟨w,b,c⟩ := p
      obtain ⟨d,g,e⟩ := q
      obtain ⟨rfl,rfl⟩ := adelante b g
      obtain ⟨rfl,h⟩ := ih c e (by simpa using l)
      exact ⟨rfl,h⟩

theorem inversa (p : Tira s r L x z) (q : Tira f t J y z) (l : L.length=J.length) :
    s=f ∧ L=J ∧ r=t ∧ x=y := by
  have a := (extremos p).2.2.symm.trans (extremos q).2.2
  refine ⟨a,?_⟩
  clear a
  induction L using List.reverseRecOn generalizing s f z J with
  | nil =>
    have h : J=[] := List.eq_nil_of_length_eq_zero l.symm
    subst J
    rw [Tira] at p q
    exact ⟨rfl,atras p q⟩
  | append_singleton k u ih =>
    have h : J≠[] := by intro v;subst J;simp at l
    generalize j : J.dropLast=D
    generalize b : J.getLast h=v
    have e : J=D++[v] := by rw [←j,←b,List.dropLast_append_getLast]
    rw [e] at q l ⊢
    obtain ⟨a,p1,p2⟩ := parte p
    obtain ⟨b,q1,q2⟩ := parte q
    rw [Tira] at p2 q2
    obtain ⟨rfl,rfl⟩ := atras p2 q2
    obtain ⟨rfl,w⟩ := ih p1 q1 (by simpa using l)
    exact ⟨rfl,w⟩

theorem prefijo (p : Tira s r L x y) (q : Tira f t J x z) (l : L.length<J.length) :
    ∃ M, J=L++s::M ∧ Tira f s M y z := by
  let a := J.take L.length
  obtain ⟨v,M,h⟩ := List.exists_cons_of_ne_nil (l:=J.drop L.length) (by
    intro h
    have e := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at e
    omega)
  have e : J=a++v::M := by rw [←h];exact (List.take_append_drop _ _).symm
  rw [e] at q
  obtain ⟨u,b,c⟩ := parte q
  obtain ⟨_,g,rfl,rfl⟩ := directa p b (by simp [a,l.le])
  exact ⟨M,by rw [e,g],c⟩

theorem sufijo (p : Tira s r L x z) (q : Tira f t J y z) (l : L.length<J.length) :
    ∃ M, J=M++r::L ∧ Tira r t M y x := by
  let j := J.length-(L.length+1)
  let a := J.take j
  obtain ⟨v,M,h⟩ := List.exists_cons_of_ne_nil (l:=J.drop j) (by
    intro h
    have e := congrArg List.length h
    simp only [List.length_drop,List.length_nil,j] at e
    omega)
  have e : J=a++v::M := by rw [←h];exact (List.take_append_drop _ _).symm
  rw [e] at q
  obtain ⟨u,b,c⟩ := parte q
  have g := congrArg List.length h
  simp only [List.length_drop,List.length_cons,j] at g
  obtain ⟨_,w,rfl,rfl⟩ := inversa p c (by omega)
  exact ⟨a,by rw [e,w],b⟩

end CodexBLecturaDeLista
#print axioms CodexBLecturaDeLista.directa
#print axioms CodexBLecturaDeLista.inversa
#print axioms CodexBLecturaDeLista.prefijo
#print axioms CodexBLecturaDeLista.sufijo
