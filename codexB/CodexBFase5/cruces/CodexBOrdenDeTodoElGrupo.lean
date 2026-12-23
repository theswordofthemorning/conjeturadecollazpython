import CodexBOrdenAlSepararse

/- Codex B · El orden se conserva al copiar, aunque los dos
   viajeros provengan de ramas de longitudes arbitrarias. -/
namespace CodexBOrdenDeTodoElGrupo
open CodexBTextoDeUves CodexBLecturaUnica CodexBRegresaPorUves
open CodexBOrdenAlSepararse CodexBSufijoDeCinco CodexBParejasDelGrupo
open CodexBSignoDeLasRamas (igual_fecha)
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z u v w a b r s t m : ℕ} {L K : List Pieza} {d e : Pieza}

theorem mismos (p : vuelve L z x) (q : vuelve K z y) : x=y ↔ largo L=largo K := by
  refine ⟨fun m=>igual_fecha (ruta p) (m.symm ▸ ruta q),fun l=>?_⟩
  rw [←al_reves] at l
  rw [←al_reves K] at l
  exact (CodexBExtremosUnicos.ultima_V l p q rfl).2

theorem simetria (p : vuelve L z x) (q : vuelve K z y)
    (f : vuelve L w u) (g : vuelve K w v) (l : y<x ↔ v<u) :
    x<y ↔ u<v := by
  have := (mismos p q).trans (mismos f g).symm
  omega

theorem paso_igual (p : enlace d x z) (q : enlace e y z) (l : paso d=paso e) : x=y := by
  exact (CodexBExtremosUnicos.ultima_V
    (by simp only [largo,l] : largo [d]=largo [e]) ((simple _ _ _).mpr p)
    ((simple _ _ _).mpr q) rfl).2

theorem inversa (a : plena L) (b : plena K)
    (p : vuelve L z x) (q : vuelve K z y) (f : vuelve L w u) (g : vuelve K w v) :
    x<y ↔ u<v := by
  induction L generalizing z w K with
  | nil =>
    have x0 : x=z := p
    have u0 : u=w := f
    have := (sube (ruta q)).1
    have := (sube (ruta g)).1
    omega
  | cons d L ih =>
    cases K with
    | nil =>
      have y0 : y=z := q
      have v0 : v=w := g
      have l : 0<largo (d::L) := by rw [largo];have := CodexBRutaAbierta.ancho d;omega
      have := (sube (ruta p)).2 l
      have := (sube (ruta f)).2 l
      omega
    | cons e K =>
      by_cases h : paso d=paso e
      · obtain ⟨r,r0,r1⟩ := (cabeza _ _ _ _).mp p
        obtain ⟨s,s0,s1⟩ := (cabeza _ _ _ _).mp q
        obtain ⟨t,t0,t1⟩ := (cabeza _ _ _ _).mp f
        obtain ⟨m,m0,m1⟩ := (cabeza _ _ _ _).mp g
        obtain rfl := paso_igual r0 s0 h
        obtain rfl := paso_igual t0 m0 h
        exact ih (fun j k=>a j (List.mem_cons_of_mem _ k))
          (fun j k=>b j (List.mem_cons_of_mem _ k)) r1 s1 t1 m1
      cases d <;> cases e
      · exact (h rfl).elim
      · exact simetria p q f g (cruce (b _ (by simp)) q p g f)
      · exact cruce (a _ (by simp)) p q f g
      exact (h rfl).elim

theorem orden (h : Par z w x u) (k : Par z w y v) : x<y ↔ u<v := by
  obtain ⟨L,p,f⟩ := h
  obtain ⟨K,q,g⟩ := k
  apply inversa (L:=(lista L).reverse) (K:=(lista K).reverse) (z:=z) (w:=w)
  · exact fun d e=>completa _ _ (List.mem_reverse.mp e)
  · exact fun d e=>completa _ _ (List.mem_reverse.mp e)
  all_goals rwa [vuelve,List.reverse_reverse,conserva]

end CodexBOrdenDeTodoElGrupo
#print axioms CodexBOrdenDeTodoElGrupo.mismos
#print axioms CodexBOrdenDeTodoElGrupo.inversa
#print axioms CodexBOrdenDeTodoElGrupo.orden
