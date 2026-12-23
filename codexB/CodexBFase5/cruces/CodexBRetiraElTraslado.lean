import CodexBTrasladaLaBola

/- Codex B · El traslado de un centro con orden compatible se
   extiende a su bola entera y la imagen no gana vecinos nuevos.
   En cada paso se usa la biyección del par de fechas mirando
   desde el vecino ya identificado. -/
namespace CodexBRetiraElTraslado
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBCartografia (Coordenadas Ruta marca anota enlace ventana tope)
open CodexBBolaDeLaCarta (Bola)
open CodexBEscalaDeLaBola (Escala)
open CodexBTrasladaLaBola (borde mueveB mismo viaje orden dos_sentidos)
open CodexBTrasladaCita (mueve factor)
open CodexBBiyectaCita (revierte)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x a b y Y n R i j m : ℕ} {u : Coordenadas} {d : ℕ → ℕ}
set_option maxHeartbeats 1500000

theorem padre (g : viajero x) (p : Bola R x y) : viajero y := by
  obtain ⟨_,_,_,r⟩ := p
  cases r with
  | cero => exact g
  | paso e _ => exact e.1

theorem retorno (s : Escala R x d) (p : Bola R x a) (q : Bola R x b)
    (h : viajero a) (l : viajero b) (t : i≤45) (f : j≤45)
    (e : iterar j b = iterar i a) (k : ℕ) (w : d a=6^45*k) (n : ℕ) :
    mueve a i 45 j b (k*(589824*n))=mueveB d n b := by
  have g := CodexBEscalaDeLaBola.vecino s p q
    (show anota b j a i (marca b j-marca a i) from ⟨e,rfl⟩) t f h l w
  rw [mueveB,g,mul_assoc,mueve]
  rfl

theorem camino (s : Escala R x d) (l : borde R x<n)
    (h : m≤R) (g : Ruta (ventana 45) y x m u) :
    Ruta (ventana 45) (mueveB d n y) (mueveB d n x) m u := by
  induction g with
  | cero => exact .cero _
  | @paso a b c k v w e r ih =>
    have A : Bola R c a := ⟨_,h,_,.paso e r⟩
    have B : Bola R c b := ⟨_,by omega,_,r⟩
    obtain ⟨p,q,i,j,t,f,m⟩ := e
    exact .paso ⟨(mismo _ _ _).mpr p,(mismo _ _ _).mpr q,i,j,t,f,
      (dos_sentidos s l A B p q t f).mp m⟩ (ih s l (by omega))

theorem retira (s : Escala R x d) (l : borde R x<n)
    (h : m≤R) (r : Ruta (ventana 45) Y (mueveB d n x) m u) :
    ∃ y, Y=mueveB d n y ∧ Ruta (ventana 45) y x m u := by
  induction m generalizing Y u with
  | zero => cases r;exact ⟨x,rfl,.cero _⟩
  | succ m ih =>
    cases r with
    | @paso A B _ _ v w e g =>
      obtain ⟨b,rfl,b₀⟩ := ih (by omega) g
      have Z : Bola R x b := ⟨_,by omega,_,b₀⟩
      obtain ⟨p,q,i,j,t,f,c⟩ := e
      obtain ⟨k,H⟩ := s.divide b
      have E := c.1
      rw [mueveB,H,mul_assoc] at E
      obtain ⟨a,F,G⟩ := revierte f t E
      have U : viajero a := by
        rw [F,mueve,mul_left_comm k 589824,mul_left_comm (factor _ _ _ _ _),
          viajero,Nat.add_mul_mod_self_left] at p
        exact p
      have V := (mismo _ _ _).mp q
      have W : Bola R x a :=
        ⟨_,h,_,.paso ⟨U,V,i,j,t,f,⟨G,rfl⟩⟩ b₀⟩
      rw [retorno s Z W V U f t G k H] at F
      rw [F] at c
      exact ⟨a,F,.paso ⟨U,V,i,j,t,f,(dos_sentidos s l W Z U V t f).mpr c⟩ b₀⟩

end CodexBRetiraElTraslado
#print axioms CodexBRetiraElTraslado.padre
#print axioms CodexBRetiraElTraslado.retorno
#print axioms CodexBRetiraElTraslado.camino
#print axioms CodexBRetiraElTraslado.retira
