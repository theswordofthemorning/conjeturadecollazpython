import CodexBCincoUnidades

/- Codex B · Ruta sin contar dos veces las piezas de 28 divisibles.
   El tiempo n es el número de bloques de 14 pasos de T. -/
namespace CodexBRutaAbierta
open CodexBTextoDeUves CodexBLecturaUnica CodexBRegresaPorUves CodexBPrevioDeV
variable {x y z n m : ℕ} {d e : Pieza} {L K : List Pieza}

def Ruta (x y n : ℕ) := ∃ L, plena L ∧ largo L=n ∧ lee L x y

theorem abre (h : lee L x y) : Ruta x y (largo L) :=
  ⟨lista L,completa L,suma L,(conserva _ _ _).mpr h⟩

theorem quieta (x : ℕ) : Ruta x x 0 := ⟨[],by simp [plena],rfl,show x=x from rfl⟩

theorem una (h : enlace d x y) : Ruta x y (paso d) := by
  have a := abre ((simple d x y).mpr h)
  rwa [largo,largo,add_zero] at a

theorem une (p : Ruta x y n) (q : Ruta y z m) : Ruta x z (n+m) := by
  obtain ⟨L,a,rfl,h⟩ := p
  obtain ⟨K,b,rfl,g⟩ := q
  have l (L K : List Pieza) : largo (L++K)=largo L+largo K := by
    induction L with
    | nil => simp [largo]
    | cons d L ih => simp only [List.cons_append,largo,ih,add_assoc]
  refine ⟨L++K,?_,l _ _,(concatena _ _ _ _).mpr ⟨y,h,g⟩⟩
  intro d u
  exact (List.mem_append.mp u).elim (a d) (b d)

theorem ancho (d : Pieza) : 1≤paso d ∧ paso d≤2 := by cases d <;> simp [paso]

theorem primera (h : Ruta x z n) :
    (x=z ∧ n=0) ∨ ∃ d y m, entera d ∧ enlace d x y ∧ Ruta y z m ∧ n=paso d+m := by
  obtain ⟨L,p,rfl,e⟩ := h
  cases L with
  | nil => exact Or.inl ⟨e,rfl⟩
  | cons d L =>
    obtain ⟨y,a,b⟩ := (show ∃ y, enlace d x y ∧ lee L y z from e)
    exact Or.inr ⟨d,y,largo L,p d (by simp),a,
      ⟨L,fun k l=>p k (List.mem_cons_of_mem _ l),rfl,b⟩,rfl⟩

theorem ultima (h : Ruta x z n) :
    (x=z ∧ n=0) ∨ ∃ d y m, entera d ∧ enlace d y z ∧ Ruta x y m ∧ n=m+paso d := by
  obtain ⟨L,p,rfl,e⟩ := h
  have w : vuelve L.reverse z x := by rw [vuelve,List.reverse_reverse];exact e
  have f : plena L.reverse := fun d v=>p d (List.mem_reverse.mp v)
  rw [←al_reves L]
  cases q : L.reverse with
  | nil =>
    rw [q] at w
    exact Or.inl ⟨w,rfl⟩
  | cons d K =>
    rw [q] at w f
    obtain ⟨y,a,b⟩ := (cabeza _ _ _ _).mp w
    refine Or.inr ⟨d,y,largo K,f d (by simp),a,⟨K.reverse,?_,al_reves _,b⟩,?_⟩
    · intro k l
      exact f k (List.mem_cons_of_mem _ (List.mem_reverse.mp l))
    rw [largo,add_comm]

theorem vacia (p : Ruta x y n) (q : ¬previo y) : x=y ∧ n=0 := by
  rcases ultima p with h|⟨d,u,_,_,a,_⟩
  · exact h
  exact (q ⟨d,u,a⟩).elim

theorem sin_tiempo (p : Ruta x y 0) : x=y := by
  rcases primera p with h|⟨d,u,m,_,_,_,g⟩
  · exact h.1
  have := ancho d;omega

theorem anterior (p : Ruta x y n) (q : Ruta x z m) (t : n≤m) :
    Ruta y z (m-n) := by
  obtain ⟨L,f,rfl,a⟩ := p
  obtain ⟨K,g,rfl,b⟩ := q
  induction L generalizing K x with
  | nil =>
    rw [lee] at a;subst x
    rw [largo,Nat.sub_zero]
    exact ⟨K,g,rfl,b⟩
  | cons d L ih =>
    cases K with
    | nil => rw [largo,largo] at t;have := ancho d;omega
    | cons e K =>
      rw [lee] at a b
      obtain ⟨u,c,h⟩ := a
      obtain ⟨v,j,k⟩ := b
      obtain ⟨rfl,rfl⟩ := primero (f d (by simp)) (g e (by simp)) c j
      rw [largo,largo] at t ⊢
      rw [Nat.add_sub_add_left]
      exact ih (fun w l=>f w (List.mem_cons_of_mem _ l)) h K
        (fun w l=>g w (List.mem_cons_of_mem _ l)) k (by omega)

end CodexBRutaAbierta
#print axioms CodexBRutaAbierta.une
#print axioms CodexBRutaAbierta.primera
#print axioms CodexBRutaAbierta.ultima
#print axioms CodexBRutaAbierta.anterior
