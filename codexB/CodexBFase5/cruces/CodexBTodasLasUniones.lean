import CodexBNuncaEseSello
import CodexBGradoEnNueve

/- Codex B · R180. Encuentro del mapa de Vicuñas (afirmación
   514) con la red de 45. Imagen exacta de la función punta.
   Cada sitio de dos entradas pertenece a ella, sin excepción. -/
namespace CodexBTodasLasUniones
open Salidas (iterar T)
open CodexBEncuentroDieciseis (viajero)
open CodexBVisitaElegida (Gana Cubierto cero cubre)
open CodexBUnaSalida (corte punta cita sigue relevo anterior dentro)
open CodexBGradoDeLaSalida (fechas seis)
open CodexBGradoEnNueve (Admite criterio)
open CodexBEntradaPorCapa (directa inversa)
open CodexBSeccionDeLaRed (siguiente)
open CodexBResiduoDeLaUve (inyectiva)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w z j : ℕ}
set_option maxHeartbeats 1450000

def Sitio (z : ℕ) := z%9=2 ∨ z%9=8
def Union (z : ℕ) := ∃ w, viajero w ∧ punta w=z

theorem por_edad (h : Gana w j z) (a : Admite w j) : Union z := by
  obtain ⟨y,u⟩ := (criterio h.origen).mpr ⟨anterior h,a⟩
  obtain ⟨⟨p,_⟩,_,e⟩ := directa u
  refine ⟨_,p,?_⟩
  rw [←siguiente p,e,u.2.2.1,h.llega]

theorem sitio (h : Sitio z) : Union z := by
  obtain ⟨w,j,g⟩ := cubre (show Cubierto z from .inr (by unfold Sitio at h;omega))
  apply por_edad g
  rcases j with _|(_|j)
  · have e := g.llega
    rw [iterar] at e
    exact .inl ⟨rfl,by unfold Sitio at h;omega⟩
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨by omega,by rw [g.llega];exact h⟩)

theorem propio (p : viajero z) (r : z%3≠0) : Union z :=
  por_edad (cero p) (.inl ⟨rfl,r⟩)

theorem primera (p : viajero w) : Union (T w) := by
  have h : Gana w 1 (T w) := by
    simpa only [iterar] using (dentro.mpr (by have := seis p;omega : 1<corte w))
  exact por_edad h (.inr (.inl rfl))

theorem imagen : Union z ↔
    Sitio z ∨ (viajero z ∧ z%3≠0) ∨ ∃ w, viajero w ∧ T w=z := by
  constructor
  · rintro ⟨w,p,rfl⟩
    have a : cita w∈fechas (sigue w) := ⟨_,inversa ⟨p,rfl⟩⟩
    have g := relevo p
    have f := g.llega
    rcases ((criterio g.origen).mp a).2 with ⟨u,r⟩|u|⟨_,u⟩
    · rw [u,iterar] at f
      exact .inr (.inl (by rw [←f];exact ⟨g.origen,r⟩))
    · rw [u,iterar,iterar] at f
      exact .inr (.inr ⟨_,g.origen,f⟩)
    rw [f] at u
    exact .inl u
  rintro (t|⟨p,h⟩|⟨w,q,rfl⟩)
  · exact sitio t
  · exact propio p h
  exact primera q

theorem unica (u : Union z) : ∃! w, viajero w ∧ punta w=z := by
  obtain ⟨w,p,e⟩ := u
  exact ⟨w,⟨p,e⟩,fun v h=>inyectiva h.1 p (h.2.trans e.symm)⟩

end CodexBTodasLasUniones
#print axioms CodexBTodasLasUniones.por_edad
#print axioms CodexBTodasLasUniones.sitio
#print axioms CodexBTodasLasUniones.propio
#print axioms CodexBTodasLasUniones.primera
#print axioms CodexBTodasLasUniones.imagen
#print axioms CodexBTodasLasUniones.unica
