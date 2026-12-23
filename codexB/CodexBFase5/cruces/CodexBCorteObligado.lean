import CodexBCortesCriticos
import CodexBRetrocesoDeUnaClase

/- Codex B · Una palabra de 43 bits que garantiza encontrar
   un corte a más tardar 42 pasos después de leerla. -/
namespace CodexBCorteObligado
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBClasesCriticas (clases pertenece)
open CodexBCortesCriticos (criterio critico)
open CodexBRetrocesoDeUnaClase (libre_iff)
open CodexBRedPorPrimerCorte (sigue)
open CodexBVentanaPorCortes (visto)
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def u : ℕ := 938329851929
def L : ℕ := 2^43
theorem datos : iterar 42 u=2231732122 ∧ peso 42 u=21 ∧ u<L ∧
    (2231732122,21)∈clases := by decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes clases
variable {x i n : ℕ}

theorem critica (n : ℕ) : critico (2231732122+3^21*(2*n)) := by
  apply criterio.mpr
  refine ⟨⟨(2231732122,21),datos.2.2.2,?_⟩,?_⟩
  · change _%3^21=2231732122
    rw [Nat.add_mul_mod_self_left]
    decide
  intro h
  have g := CodexBNudoDeV.cuatro (en h)
  omega

theorem obliga (h : x%L=u) : ¬visto 44 (iterar 42 x) := by
  have f := Nat.mod_add_div x L
  rw [h,L,show 43=42+1 by rfl,pow_succ,mul_assoc] at f
  rw [←f]
  rw [(alzar 42 u _).1,datos.1,datos.2.1]
  exact libre_iff.mp (critica _).2

def evita (x n : ℕ) := ∀ j<n, iterar (43*j) x%L≠u

theorem evita_si (e : sigue (visto 44) x (43*n)) : evita x n := by
  intro j l b
  apply obliga b
  rw [←sumar]
  exact e _ (by omega)

theorem baja : evita x (n+1) ↔ x%L≠u ∧ evita (iterar 43 x) n := by
  constructor
  · intro h
    refine ⟨by simpa only [mul_zero,iterar] using h 0 (by omega),fun j l=>?_⟩
    rw [←sumar,show 43+43*j=43*(j+1) by omega]
    exact h _ (by omega)
  rintro ⟨a,b⟩ (_|j) l
  · simpa only [mul_zero,iterar] using a
  rw [show 43*(j+1)=43+43*j by omega,sumar]
  exact b j (by omega)

end CodexBCorteObligado
#print axioms CodexBCorteObligado.datos
#print axioms CodexBCorteObligado.critica
#print axioms CodexBCorteObligado.obliga
#print axioms CodexBCorteObligado.evita_si
#print axioms CodexBCorteObligado.baja
