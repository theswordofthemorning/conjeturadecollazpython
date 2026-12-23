import CodexBReconoceLaPareja

/- Codex B · El orden relativo de todos los caminos al centro,
   contando también una arista de cierre entre dos puntos de la
   bola, se decide en el propio mapa. Una discrepancia sólo admite
   un número finito de centros. -/
namespace CodexBOrdenDeLaBola
open Real
open CodexBCartografia (Coordenadas Ruta enlace ventana tope)
open CodexBBolaDeLaCarta (Bola Vista)
open CodexBComparacionDeRutas (Inversion valor formula)
open CodexBRedEnUno (Igual radio)
open CodexBOrdenDelMapa (paso limite separados)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x X a A b B y Y n R S : ℕ} {u v : Coordenadas} {F : ℕ → ℕ → Prop}
set_option maxHeartbeats 2400000

def Hilo (R x y : ℕ) (u : Coordenadas) := ∃ n≤R, Ruta (ventana 45) y x n u
def Lectura (R x y : ℕ) (u : Coordenadas) :=
  Hilo R x y u ∨ (Bola R x y ∧ ∃ z v w, enlace (ventana 45) y z v ∧
    Hilo R x z w ∧ u=v+w)
def Compatible (R x : ℕ) :=
  ∀ ⦃a b u v⦄, Lectura R x a u → Lectura R x b v → a≤b → valor u≤valor v

theorem dentro (p : Hilo R x y u) : Bola R x y := by
  obtain ⟨n,l,t⟩ := p
  exact ⟨n,l,u,t⟩

theorem cabe (p : Lectura R x y u) : Bola R x y :=
  p.elim dentro And.left

theorem larga (p : Lectura R x y u) : Hilo (R+1) x y u := by
  rcases p with ⟨n,l,t⟩|⟨_,z,v,w,e,⟨n,l,t⟩,rfl⟩
  · exact ⟨n,by omega,t⟩
  exact ⟨n+1,by omega,.paso e t⟩

theorem vuelta (g : Vista R x X F) : Vista R X x (fun Y y=>F y Y) where
  centro := g.centro
  izquierda := g.derecha
  derecha := g.izquierda
  orden p q := (g.orden p q).symm
  etiqueta p := (g.etiqueta p).symm
  pesos p i h := (g.pesos p i h).symm
  cita p q i l j m u := (g.cita p q i l j m u).symm
  arista p q u := (g.arista p q u).symm
  rutas p n l u := (g.rutas p n l u).symm

theorem pasa (g : Vista R x X F) (f : F y Y) (p : Lectura R x y u) :
    Lectura R X Y u := by
  rcases p with ⟨n,l,t⟩|⟨_,z,v,w,e,⟨n,l,t⟩,rfl⟩
  · exact .inl ⟨n,l,(g.rutas f n l u).mp t⟩
  obtain ⟨Z,s⟩ := (g.izquierda z).mp ⟨n,l,w,t⟩
  exact .inr ⟨(g.derecha Y).mpr ⟨_,f⟩,Z,v,w,(g.arista f s v).mp e,
    ⟨n,l,(g.rutas s n l w).mp t⟩,rfl⟩

theorem lleva (g : Vista R x X F) (h : Compatible R X) : Compatible R x := by
  intro a b u v p q e
  obtain ⟨A,t⟩ := (g.izquierda a).mp (cabe p)
  obtain ⟨B,r⟩ := (g.izquierda b).mp (cabe q)
  exact h (pasa g t p) (pasa g r q) ((g.orden t r).mp e)

theorem mismo (h : Igual R x X) : Compatible R x ↔ Compatible R X := by
  obtain ⟨_,g⟩ := h
  exact ⟨lleva (vuelta g),lleva g⟩

theorem tope_alto (p : Hilo (R+1) x a u) (q : Hilo (R+1) x b v)
    (r : a≤b) (s : limite (radio R)≤x) : valor u≤valor v := by
  obtain ⟨n,l,t⟩ := p
  obtain ⟨m,k,f⟩ := q
  obtain ⟨j,t₁,i,t₂,g⟩ := tope t
  obtain ⟨d,f₁,c,f₂,e⟩ := tope f
  have P : n*45≤radio R := by unfold radio;omega
  have Q : m*45≤radio R := by unfold radio;omega
  have H : paso (radio R) x i j a ≤ paso (radio R) x c d b := by
    by_contra! z
    exact r.not_gt (separados s (f₂.trans Q) (f₁.trans Q) e.1
      (t₂.trans P) (t₁.trans P) g.1 z)
  have r₁ := log_le_log (by unfold paso CodexBTrasladaCita.factor;positivity :
    (0:ℝ)<paso (radio R) x i j a)
    (show (paso (radio R) x i j a:ℝ)≤paso (radio R) x c d b by exact_mod_cast H)
  rw [formula g (t₂.trans P) (t₁.trans P),formula e (f₂.trans Q) (f₁.trans Q)] at r₁
  exact le_of_add_le_add_left r₁

theorem alta (s : limite (radio R)≤x) : Compatible R x :=
  fun _ _ _ _ p q h=>tope_alto (larga p) (larga q) h s

theorem finita (e : ¬Compatible R x) (p : Igual R x X) : X<limite (radio R) :=
  lt_of_not_ge (fun l=>e ((mismo p).mpr (alta l)))

theorem corta (g : Inversion R x) : ¬Compatible R x := by
  obtain ⟨a,b,n,m,u,v,h,l,k,p,q,t⟩ := g
  exact fun c=>t.not_ge (c (.inl ⟨n,l,p⟩) (.inl ⟨m,k,q⟩) h.le)

end CodexBOrdenDeLaBola
#print axioms CodexBOrdenDeLaBola.larga
#print axioms CodexBOrdenDeLaBola.mismo
#print axioms CodexBOrdenDeLaBola.alta
#print axioms CodexBOrdenDeLaBola.finita
#print axioms CodexBOrdenDeLaBola.corta
