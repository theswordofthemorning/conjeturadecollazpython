import CodexBAvocetasUnaColumnaDePesoAlto

/- Codex B · R728 · Avocetas. La respuesta afirmativa del algoritmo se instala en todos los niveles suficientemente altos. El margen mide ambas distancias a la fecha j. -/
namespace CodexBAvocetasDelBitAlTramo
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasInstalarUnDestino (ancho instala)
open CodexBAvocetasLejosDeAmbosBordes (rama)
open CodexBAvocetasCambioDeExponente (Admisible)
open CodexBAvocetasDecisionDeUnDesfase (algoritmo alto)
open CodexBAvocetasUnaColumnaDePesoAlto (unidad)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

-- En profundidad j+g, una rama se lee en j+g+5 y la otra en j.
def Acierto (g M p q j i : ℕ) :=
  M< iterar j (V i) ∧ iterar j (V i)+M<ancho g (peso j (V i)) ∧
  iterar (j+g+5) (N (j+g) i p)=iterar j (N (j+g) i q)

def Racha (g M p q j L : ℕ) :=
  ∃ i, 0 < i ∧ i+L<2^(j+g) ∧ ∀ a≤L, Acierto g M p q j (i+a)

def Plenas (g M p q : ℕ) := ∀ L, ∃ H, ∀ j≥H, Racha g M p q j L

def bit (g M p q : ℕ) := algoritmo (g+5) (2^g*18) M p q

variable {g M p q j i : ℕ}

theorem tres (g : ℕ) : 3∣2^g*18 := dvd_mul_of_dvd_right (by decide) _

theorem equiv (g M p q j i : ℕ) :
    Acierto g M p q j i ↔
    Admisible (g+5) (2^g*18) M p q (peso j (V i)) (iterar j (V i)) := by
  have t : CodexBTrazo.Trazo j (peso j (V i)) (V i) (iterar j (V i)) := ⟨rfl,rfl⟩
  rw [Acierto,add_assoc,sumar,rama t,rama t]
  exact ⟨fun h=>⟨unidad j i,h.1,h.2.1,h.2.2⟩,fun h=>⟨h.izquierda,h.derecha,h.cita⟩⟩

theorem suficientes (h : bit g M p q=true) : Plenas g M p q := by
  intro L
  obtain ⟨W,f⟩ := instala L
  obtain ⟨w,t,y,u⟩ := (alto (by omega : 0<g+5) (tres g) M p q).mp h W
  obtain ⟨H,r⟩ := f w t
  refine ⟨H,fun j l=>?_⟩
  obtain ⟨i,b,z,a⟩ := r j l g y u.unidad ((Nat.le_add_right ..).trans_lt u.derecha)
  refine ⟨i,b,z,fun k e=>?_⟩
  obtain ⟨c,d⟩ := a k e
  rw [equiv,c,d]
  exact u

end CodexBAvocetasDelBitAlTramo
#print axioms CodexBAvocetasDelBitAlTramo.tres
#print axioms CodexBAvocetasDelBitAlTramo.equiv
#print axioms CodexBAvocetasDelBitAlTramo.suficientes
