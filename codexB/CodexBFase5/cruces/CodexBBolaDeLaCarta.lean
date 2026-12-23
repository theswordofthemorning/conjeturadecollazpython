import CodexBAvanzaLaCarta

/- Codex B · Bola inducida de la red de 45. La misma
   correspondencia sirve para todas las rutas y todos los enlaces.
   Se incluye el cierre de las aristas entre vecinos de la última capa. -/
namespace CodexBBolaDeLaCarta
open CodexBCartaEntera (carta)
open CodexBPuntosDeLaCarta
open CodexBAvanzaLaCarta
open CodexBCartografia (Ruta anota enlace ventana tope)
open CodexBEncuentroDieciseis (viajero)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar peso QuinceMenos.pendientes
variable {D R x X y Y z Z n : ℕ} {u : ℤ × ℤ}
set_option maxHeartbeats 2700000

def Bola (R x y : ℕ) := ∃ n≤R, ∃ u, Ruta (ventana 45) y x n u

structure Vista (R x X : ℕ) (F : ℕ → ℕ → Prop) : Prop where
  centro : F x X
  izquierda : ∀ y, Bola R x y ↔ ∃ Y, F y Y
  derecha : ∀ Y, Bola R X Y ↔ ∃ y, F y Y
  orden : ∀ {y Y z Z}, F y Y → F z Z → (y≤z ↔ Y≤Z)
  etiqueta : ∀ {y Y}, F y Y → y%589824=Y%589824
  pesos : ∀ {y Y}, F y Y → ∀ s≤45, peso s y=peso s Y
  cita : ∀ {y Y z Z}, F y Y → F z Z → ∀ s≤45, ∀ t≤45, ∀ u,
    anota y s z t u ↔ anota Y s Z t u
  arista : ∀ {y Y z Z}, F y Y → F z Z → ∀ u,
    enlace (ventana 45) y z u ↔ enlace (ventana 45) Y Z u
  rutas : ∀ {y Y}, F y Y → ∀ n≤R, ∀ u,
    Ruta (ventana 45) y x n u ↔ Ruta (ventana 45) Y X n u

theorem alcance (r : Ruta (ventana 45) y x n u) (h : n*45≤D) : Alcance D x y := by
  obtain ⟨i,a,j,b,e⟩ := tope r
  exact ⟨j,b.trans h,i,a.trans h,e.1⟩

theorem hasta (q : Bola R x y) : Alcance (R*45) x y := by
  obtain ⟨_,l,_,r⟩ := q
  exact alcance r (by omega)

theorem camino (h : carta D 589824 x=carta D 589824 X) (l : n*45+45≤D)
    (r : Ruta (ventana 45) y x n u) :
    ∃ Y, Une D 589824 x X y Y ∧ Ruta (ventana 45) Y X n u := by
  induction r generalizing X with
  | cero => exact ⟨_,centro h,.cero _⟩
  | @paso a b c n u v e g f =>
    obtain ⟨B,p,q⟩ := f h (by omega)
    have t := Ruta.paso e g
    obtain ⟨A,s⟩ := punto h (alcance t (by omega))
    have u₁ := alcance t (le_refl ((n+1)*45))
    have v₁ := alcance g (by omega : n*45≤(n+1)*45)
    exact ⟨A,s,.paso ((mismo_enlace h s p u₁ v₁ l).mp e) q⟩

theorem caminos (h : carta D 589824 x=carta D 589824 X) (l : n*45+45≤D)
    (p : Une D 589824 x X y Y) :
    Ruta (ventana 45) y x n u ↔ Ruta (ventana 45) Y X n u := by
  constructor
  · intro r
    obtain ⟨Z,e,t⟩ := camino h l r
    rwa [(iguales h p e).mp rfl]
  intro r
  obtain ⟨z,e,t⟩ := camino h.symm l r
  rwa [(iguales h p (vuelta e)).mpr rfl]

theorem bola (h : carta D 589824 x=carta D 589824 X) (l : R*45+45≤D) :
    ∃ F, Vista R x X F := by
  let F := fun y Y=> Bola R x y ∧ Une D 589824 x X y Y
  have a : Bola R x x := ⟨0,Nat.zero_le _,0,.cero _⟩
  refine ⟨F,⟨a,centro h⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨k,t,u,r⟩
      obtain ⟨Y,g,_⟩ := camino h (by omega) r
      exact ⟨Y,⟨k,t,u,r⟩,g⟩
    rintro ⟨Y,p,_⟩
    exact p
  · intro Y
    constructor
    · rintro ⟨k,t,u,r⟩
      obtain ⟨y,p,q⟩ := camino h.symm (by omega) r
      exact ⟨y,⟨k,t,u,q⟩,vuelta p⟩
    rintro ⟨y,⟨k,t,u,r⟩,p⟩
    exact ⟨k,t,u,(caminos h (by omega) p).mp r⟩
  · exact fun p q=>orden h p.2 q.2
  · exact fun p=>etiqueta p.2
  · exact fun p _ _=>(fragmento h (by decide) p.2 (hasta p.1) (by omega)).2
  · exact fun p q _ _ _ _ _=>marca_igual h (by decide) p.2 q.2
      (hasta p.1) (hasta q.1) (by omega) (by omega)
  · exact fun p q _=>mismo_enlace h p.2 q.2 (hasta p.1) (hasta q.1) l
  exact fun p _ _ _=>caminos h (by omega) p.2

end CodexBBolaDeLaCarta
#print axioms CodexBBolaDeLaCarta.alcance
#print axioms CodexBBolaDeLaCarta.camino
#print axioms CodexBBolaDeLaCarta.caminos
#print axioms CodexBBolaDeLaCarta.bola
