import CodexBRetiraElTraslado

/- Codex B · Un criterio intrínseco de repetición para la bola
   ordenada de la red de 45. Incluye los enlaces dentro de la
   última capa y el caso R=0. -/
namespace CodexBCopiaLaBola
open CodexBEncuentroDieciseis (viajero)
open CodexBCartografia (Coordenadas Ruta anota enlace ventana)
open CodexBBolaDeLaCarta (Bola Vista)
open CodexBEscalaDeLaBola (Escala)
open CodexBTrasladaLaBola (borde mueveB mismo viaje orden dos_sentidos marca_padre mide)
open CodexBRetiraElTraslado (padre camino retira)
open CodexBOrdenDeLaBola (Compatible)
open CodexBRedEnUno (Igual radio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x a b y Y n R i j m : ℕ} {u : Coordenadas} {d : ℕ → ℕ}
set_option maxHeartbeats 1250000

theorem inyectiva (s : Escala R x d) (p : Bola R x a) (q : Bola R x b)
    (g : mueveB d n a=mueveB d n b) : a=b :=
  le_antisymm ((orden s p q n).mpr g.le) ((orden s q p n).mpr g.ge)

theorem completa (s : Escala R x d) (l : borde R x<n) (p : Bola R x a)
    (f : m≤R) :
    Ruta (ventana 45) a x m u ↔ Ruta (ventana 45) (mueveB d n a) (mueveB d n x) m u := by
  refine ⟨camino s l f,fun r=>?_⟩
  obtain ⟨b,g,t⟩ := retira s l f r
  rwa [inyectiva s p ⟨_,f,_,t⟩ g]

theorem vista (h : viajero x) (s : Escala R x d) (l : borde R x<n) :
    Igual R x (mueveB d n x) := by
  let F := fun y Y=>Bola R x y ∧ Y=mueveB d n y
  have C : Bola R x x := ⟨0,Nat.zero_le _,0,.cero _⟩
  refine ⟨F,⟨C,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y
    exact ⟨fun p=>⟨_,p,rfl⟩,fun ⟨_,p,_⟩=>p⟩
  · intro Y
    constructor
    · rintro ⟨m,f,u,r⟩
      obtain ⟨y,g,t⟩ := retira s l f r
      exact ⟨_,⟨m,f,u,t⟩,g⟩
    rintro ⟨y,⟨m,f,u,r⟩,rfl⟩
    exact ⟨m,f,u,camino s l f r⟩
  · rintro a _ b _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact orden s p q n
  · rintro a _ ⟨_,rfl⟩
    exact marca_padre _ _ _
  · rintro a _ ⟨_,rfl⟩ i t
    exact (mide s t _ _).2.symm
  · rintro a _ b _ ⟨p,rfl⟩ ⟨q,rfl⟩ i t j f u
    exact dos_sentidos s l p q (padre h p) (padre h q) t f
  · rintro a _ b _ ⟨p,rfl⟩ ⟨q,rfl⟩ u
    rw [enlace,enlace,mismo,mismo]
    constructor
    · rintro ⟨A,B,i,j,t,f,e⟩
      exact ⟨A,B,i,j,t,f,(dos_sentidos s l p q A B t f).mp e⟩
    rintro ⟨A,B,i,j,t,f,e⟩
    exact ⟨A,B,i,j,t,f,(dos_sentidos s l p q A B t f).mpr e⟩
  rintro a _ ⟨p,rfl⟩ m f u
  exact completa s l p f

def periodo (R : ℕ) := 6^radio R*589824

theorem traslada (h : viajero x) (p : Compatible R x) (l : borde R x<n) :
    Igual R x (x+periodo R*n) := by
  obtain ⟨d,s⟩ := CodexBEscalaDeLaBola.existe p
  have t := vista h s l
  rw [mueveB,CodexBEscalaDeLaBola.centro s,←mul_assoc] at t
  exact t

end CodexBCopiaLaBola
#print axioms CodexBCopiaLaBola.inyectiva
#print axioms CodexBCopiaLaBola.completa
#print axioms CodexBCopiaLaBola.vista
#print axioms CodexBCopiaLaBola.traslada
