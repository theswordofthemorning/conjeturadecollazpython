import CodexBPerfilDeUnGrupo

/- Codex B · Se emparejan viajeros y no sólo anotaciones.
   La misma correspondencia respeta todas las listas entre ellos. -/
namespace CodexBParejasDelGrupo
open CodexBPerfilDeUnGrupo CodexBTextoDeUves CodexBRutaAbierta
open CodexBComponenteIlimitada CodexBRedDeOmar
open CodexBSignoDeLasRamas (igual_fecha)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z w u v a b n : ℕ} {L K : List Pieza} {d : Pieza}

def Par (z w x y : ℕ) := ∃ L, lee L x z ∧ lee L y w
def atras (z x : ℕ) := ∃ n, Ruta x z n

theorem misma (p : lee L x z) (q : lee K x z) (u v : ℕ) : lee L u v ↔ lee K u v :=
  (CodexBExtremosUnicos.o_iguales_o_disjuntas (igual_fecha (abre p) (abre q))
    p q (Or.inl rfl)).2.2.2 u v

theorem rev (h : Par z w x y) : Par w z y x := by
  obtain ⟨L,a,b⟩ := h;exact ⟨L,b,a⟩

theorem sigue (h : Par z w x y) (L : List Pieza) : lee L x z ↔ lee L y w := by
  obtain ⟨K,a,b⟩ := h
  exact ⟨fun p=>(misma p a y w).mpr b,fun p=>(misma p b x z).mpr a⟩

theorem unico (h : Par z w x y) (g : Par z w x v) : y=v := by
  obtain ⟨L,p,q⟩ := g
  exact (CodexBExtremosUnicos.ultima_V rfl ((sigue h L).mp p) q rfl).2

theorem rutas (h : Par z w x y) (n : ℕ) : Ruta x z n ↔ Ruta y w n := by
  simp only [Ruta,sigue h]

theorem origen (h : Par z w x y) : atras z x ∧ atras w y := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨⟨_,abre p⟩,_,abre q⟩

theorem todos (p : Mismo z w) : atras z x ↔ ∃ y, Par z w x y := by
  refine ⟨?_,fun ⟨_,h⟩=>(origen h).1⟩
  rintro ⟨_,L,_,_,e⟩
  obtain ⟨y,f⟩ := (p.textos L).mp ⟨x,e⟩
  exact ⟨y,L,e,f⟩

theorem arbol (p : Mismo z w) (h : Par z w x y) : x%589824=y%589824 := by
  obtain ⟨L,f,g⟩ := h
  cases L with
  | nil => rw [lee] at f g;rw [f,g];exact p.padre
  | cons d L =>
    rw [lee] at f g
    obtain ⟨_,a,_⟩ := f
    obtain ⟨_,b,_⟩ := g
    cases d <;> rw [enlace] at a b <;> exact a.1.2.trans b.1.2.symm

theorem enlace_lista (h : Par z w x y) (g : Par z w a b) (p : lee L x a) : lee L y b := by
  obtain ⟨K,u,v⟩ := g
  have c := (concatena L K x z).mpr ⟨a,p,u⟩
  obtain ⟨t,f,q⟩ := (concatena L K y w).mp ((sigue h _).mp c)
  have e := (CodexBExtremosUnicos.ultima_V rfl q v rfl).2
  exact e ▸ f

theorem todas (h : Par z w x y) (g : Par z w a b) (L : List Pieza) :
    lee L x a ↔ lee L y b := ⟨enlace_lista h g,enlace_lista (rev h) (rev g)⟩

theorem piezas (h : Par z w x y) (g : Par z w a b) (d : Pieza) :
    enlace d x a ↔ enlace d y b := by
  rw [←simple,←simple,todas h g]

theorem entero (h : terminal z) : Misma z x ↔ atras z x := by
  refine ⟨barrera (quieta _) h,?_⟩
  rintro ⟨n,p⟩
  exact ⟨z,0,n,quieta _,p⟩

theorem simetrica (p : Mismo z w) : Mismo w z :=
  ⟨p.padre.symm,p.final.symm,fun _=>(p.textos _).symm⟩

theorem corresponde (p : Mismo z w) (h : terminal z) (u : Misma z x) : ∃! y, Par z w x y := by
  obtain ⟨y,g⟩ := (todos p).mp ((entero h).mp u)
  exact ⟨y,g,fun _ f=>unico f g⟩

end CodexBParejasDelGrupo
#print axioms CodexBParejasDelGrupo.unico
#print axioms CodexBParejasDelGrupo.arbol
#print axioms CodexBParejasDelGrupo.todas
#print axioms CodexBParejasDelGrupo.piezas
#print axioms CodexBParejasDelGrupo.corresponde
