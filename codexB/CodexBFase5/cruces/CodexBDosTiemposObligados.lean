import CodexBExtremosDeRama

/- Codex B · En un componente certificado se calculan las dos
   distancias exactas. No hay una tercera rama ni un encuentro
   en un vértice anterior que mejore los plazos. -/
namespace CodexBDosTiemposObligados
open CodexBTextoDeUves CodexBRutaAbierta CodexBExtremosDeRama CodexBNudoCorto
open CodexBRegresaPorUves CodexBRedDeOmar CodexBSufijoDeCinco
variable {x y z w a b n m i j k : ℕ}

structure Horquilla (a x z b n : ℕ) : Prop where
  corta : C14 b z
  larga : C28 a z
  base : Inicio a
  falta : Salidas.iterar 14 a%4≠2
  fin : Final z
  punta : max a x ≤ z
  rama : Rama (max a x) x b n

theorem origenes (p : Horquilla a x z b n) (h : Ruta y z i) :
    (y=a ∧ i=2) ∨ (y=x ∧ i=n+1) ∨ max a x ≤ y := by
  rcases CodexBRutaAbierta.ultima h with u|⟨d,w,k,_,e,r,t⟩
  · exact Or.inr (Or.inr (by have := p.punta;omega))
  cases d with
  | una s g =>
    have eq := (corta e p.corta).2.2
    subst w
    rcases p.rama.2 _ _ r with u|u
    · rw [paso] at t;right;left;omega
    exact Or.inr (Or.inr u)
  | dos s g =>
    have eq := (atras e p.larga).2
    subst w
    obtain ⟨rfl,rfl⟩ := vacia r (inicial p.base)
    exact Or.inl ⟨rfl,t⟩

theorem llega (p : Horquilla a x z b n) : Ruta x z (n+1) := une p.rama.1 (ruta14 p.corta)

theorem distancias (p : Horquilla a x z b n) (d : a≠x) (h : Ruta a w i) (g : Ruta x w j) :
    i=2 ∧ j=n+1 := by
  obtain ⟨k,f,t⟩ := prolonga p.fin (ruta28 p.larga) h
  have l : i=2 := by
    by_contra! b0
    have o : i≠1 := fun u=>una_imposible p.falta (by rwa [←u])
    have u : i=0 := by omega
    have v := sin_tiempo (u ▸ h : Ruta a w 0)
    subst w
    exact d (vacia g (inicial p.base)).1.symm
  obtain ⟨u,r,q⟩ := prolonga p.fin (llega p) g
  have v : k=0 := by omega
  have e := sin_tiempo (v ▸ f : Ruta w z 0)
  subst w
  have := termina p.fin r
  omega

theorem fuerza_largo (p : Horquilla a x z b n) (l : a<x) :
    (¬Minima x) ∧ ∀ y w i j, y<x → Ruta x w i → Ruta y w j → y=a ∧ i=n+1 ∧ j=2 := by
  have c : Misma x a := ⟨z,_,_,llega p,ruta28 p.larga⟩
  refine ⟨fun h=>l.not_ge (h _ c),?_⟩
  intro y w i j t f g
  obtain ⟨k,h,_⟩ := prolonga p.fin (llega p) f
  have v : y=a := by have := origenes p (une g h);omega
  subst y
  obtain ⟨v,u⟩ := distancias p l.ne g f
  exact ⟨rfl,u,v⟩

theorem fuerza_corto (p : Horquilla a x z b n) (l : x<a) :
    (¬Minima a) ∧ ∀ y w i j, y<a → Ruta a w i → Ruta y w j → y=x ∧ i=2 ∧ j=n+1 := by
  have c : Misma a x := ⟨z,_,_,ruta28 p.larga,llega p⟩
  refine ⟨fun h=>l.not_ge (h _ c),?_⟩
  intro y w i j t f g
  obtain ⟨k,h,_⟩ := prolonga p.fin (ruta28 p.larga) f
  have v : y=x := by have := origenes p (une g h);omega
  subst y
  exact ⟨rfl,distancias p l.ne' f g⟩

end CodexBDosTiemposObligados
#print axioms CodexBDosTiemposObligados.origenes
#print axioms CodexBDosTiemposObligados.distancias
#print axioms CodexBDosTiemposObligados.fuerza_largo
#print axioms CodexBDosTiemposObligados.fuerza_corto
