import CodexBInversionEnCadaClase

/- Codex B · El mínimo de enlaces necesarios para ver una pareja
   invertida es un entero positivo, invariante de la clase.
   Se minimiza sobre la clase entera, no desde un punto elegido. -/
namespace CodexBAnchoDeInversion
open Salidas (iterar)
open Reinicios (peso)
open IgualdadIdentitaria Hienas
open CodexBIdentidad (shortcut)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBInversionEnCadaClase (Cruce de_cualquiera)
open CodexBInversionLocal (ejemplo acierta)
open CodexBCartografia (anota Ruta ventana marca camino)
open CodexBComparacionDeRutas (valor mide)
open CodexBCartaEnUno (Tramo lab suelo)
open CodexBBrechaDelMapa (Brecha)
open CodexBCosteDelUno (cobra baja)
open CodexBDistanciaConCoordenadas (reduce)
open CodexBAlcanceDeUnRelevo (margen)
open scoped Classical
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y n D m a b : ℕ}
set_option maxHeartbeats 2400000

def Tiene (x n : ℕ) := ∃ a b, viajero a ∧ viajero b ∧ Identicos b x ∧ Cruce n a b

theorem hay (p : 0<x) : ∃ n, Tiene x n := by
  obtain ⟨a,b,n,u,v,_,q,t⟩ := de_cualquiera p 0
  exact ⟨n,a,b,u,v,q,t⟩

noncomputable def ancho (x : ℕ) := if p : 0<x then Nat.find (hay p) else 0

theorem realiza (p : 0<x) : Tiene x (ancho x) := by
  rw [ancho,dite_eq_left p]
  exact Nat.find_spec _

theorem minimo (p : 0<x) (h : Tiene x n) : ancho x≤n := by
  rw [ancho,dite_eq_left p]
  exact Nat.find_min' _ h

theorem positivo (p : 0<x) : 1≤ancho x := by
  have f := realiza p
  by_contra! l
  rw [show ancho x=0 by omega] at f
  obtain ⟨_,_,_,_,_,g,_,r,_⟩ := f
  cases r
  omega

theorem lleva (p : Identicos x y) (h : Tiene x n) : Tiene y n := by
  obtain ⟨a,b,s,t,f,g⟩ := h
  exact ⟨a,b,s,t,identicos_trans f p,g⟩

theorem invariante (p : 0<x) (q : 0<y) (g : Identicos x y) : ancho x=ancho y :=
  le_antisymm (minimo p (lleva (identicos_symm g) (realiza q)))
    (minimo q (lleva g (realiza p)))

theorem ejemplo_uno : Tiene 1 1 := by
  obtain ⟨p,l,t⟩ := ejemplo
  have e := acierta p
  obtain ⟨u,v,g,h,k,w,r⟩ := p
  let f : anota 8751 34 8895 45 (marca 8751 34-marca 8895 45) := ⟨w,rfl⟩
  refine ⟨8751,8895,u,v,e.2.1,g,_,CodexBCartografia.camino ⟨u,v,34,45,h,k,f⟩,?_⟩
  rw [mide f,sub_pos]
  exact CodexBImparAntesDeInvertir.angulos r

theorem piso (h : Tramo m) (q : 0<m) (c : Brecha m D)
    (t : Tiene x n) (l : (n+1)*45≤2*D) : Identicos x 1 := by
  obtain ⟨a,b,u,v,f,r,w,e,z⟩ := t
  cases n with
  | zero => cases e;omega
  | succ n =>
    obtain ⟨j,k,d,s,y,t,g,u₀⟩ := reduce e
    have a₀ := (margen 45 a j).2
    have b₀ := (margen 45 b k).2
    have h₁ := y.trans a₀
    have h₂ := g.trans b₀
    rw [mide u₀,sub_pos] at z
    have F := c s t _ _ (by omega) (by omega) (by omega)
      (Cota.tope _ _) (Cota.tope _ _) z
    by_contra! m₀
    have B := suelo h (by have := grande v;omega : 0<b)
      (fun m₁=>m₀ (identicos_trans (identicos_symm f) m₁))
    exact F.not_ge (cobra q (baja B u₀.1) B r.le u₀.1)

theorem uno (p : 0<x) : ancho x=1 ↔ Identicos x 1 := by
  constructor
  · intro e
    exact piso lab (by decide) (CodexBDosUmbrales.laboratorio le_rfl) (realiza p) (by omega)
  intro h
  exact le_antisymm (minimo p (lleva (identicos_symm h) ejemplo_uno)) (positivo p)

theorem laboratorio (p : 0<x) : ancho x=1 ∨ 25≤ancho x := by
  by_cases l : 25≤ancho x
  · exact .inr l
  exact .inl ((uno p).mpr
    (piso lab (by decide) (CodexBDosUmbrales.laboratorio le_rfl) (realiza p) (by omega)))

theorem externo (f : Tramo (2^71)) (p : 0<x) :
    ancho x=1 ∨ 2537962835≤ancho x := by
  by_cases l : 2537962835≤ancho x
  · exact .inr l
  exact .inl ((uno p).mpr
    (piso f (by decide) (CodexBDosUmbrales.grande le_rfl) (realiza p) (by omega)))

theorem completa : Collatz ↔ ∀ x, 0<x → ancho x=1 :=
  ⟨fun h x p=>(uno p).mpr ((llega_a_1_iff _).mp (h x p)),
    fun h x p=>(llega_a_1_iff _).mpr ((uno p).mp (h x p))⟩

end CodexBAnchoDeInversion
#print axioms CodexBAnchoDeInversion.hay
#print axioms CodexBAnchoDeInversion.realiza
#print axioms CodexBAnchoDeInversion.positivo
#print axioms CodexBAnchoDeInversion.invariante
#print axioms CodexBAnchoDeInversion.piso
#print axioms CodexBAnchoDeInversion.uno
#print axioms CodexBAnchoDeInversion.laboratorio
#print axioms CodexBAnchoDeInversion.externo
#print axioms CodexBAnchoDeInversion.completa
