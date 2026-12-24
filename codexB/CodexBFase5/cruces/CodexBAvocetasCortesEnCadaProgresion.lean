import CodexBAvocetasLosMismosDestinos

/- Codex B · R959 · Avocetas. En cualquier progresión hay bloques arbitrariamente largos, con inicio en el resto elegido, donde cada flecha admite por separado una señal que sólo rompe esa flecha y es nula en todo el prefijo solicitado. -/
namespace CodexBAvocetasCortesEnCadaProgresion
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasLasSeisEntradasImpares (Siete todas)
open CodexBAvocetasSieteLeyesExactas (exactas)
open CodexBAvocetasUnaFilaConDosEscalas (h primera intervalo)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz llega_a_1_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b n m r k t : ℕ} {f g : Fila}
open CodexBAvocetasUnMapaDeSieteRamas (H fija positiva flecha criterio)
open CodexBAvocetasTodasLasFlechas (siete rama0 rama1 rama2 rama3 rama4 rama5 rama6 rama7)
open CodexBAvocetasLaDinamicaDeLosIndices (aplica Visita senal lectura si_misma excepto via)
open CodexBAvocetasUnaUnicaFlechaRota (suma transita uno unica)
open CodexBAvocetasEscaparDeTodoPrefijo (umbral Corte)
open CodexBAvocetasUnaFilaConDosEscalas (seis)
open CodexBAvocetasLaDinamicaDeLosIndices (llegada)
open CodexBTodasLasClasesEnCadaLinea (linea bloque)
open CodexBHojaFija (claseDe)
open IgualdadIdentitaria (Identicos identicos_symm LlegaA1)
open CodexBAvocetasLosMismosDestinos (muchas)

theorem tramos (p : 0<m) (q : 0<b) (a r n z k : ℕ) :
    ∃ j>z, r≡j [MOD b] ∧ ∀ i≤n, Corte k (a+m*(j+i)) := by
  obtain ⟨M,t,u⟩ := umbral k
  obtain ⟨j,h,v,c⟩ := muchas p q a r n (M+z)
  refine ⟨j,by omega,v,?_⟩
  intro i l
  have s : M<a+m*(j+i) := by have := Nat.le_mul_of_pos_left (j+i) p;omega
  exact ⟨by omega,c i l,u _ s (c i l),unica (by omega) (c i l)⟩

def Omite (a m : ℕ) (g : Fila) :=
  ∀ x, (¬∃ t, x=a+m*t) → g x=g (H x)

theorem ninguna (p : 0<m) (a k : ℕ) :
    ∃ g, Omite a m g ∧ (∀ x≤k, g x=false) ∧ ¬Siete g := by
  obtain ⟨j,_,_,h⟩ := tramos p (by decide : 0<1) a 0 0 0 k
  let y := a+m*(j+0)
  obtain ⟨_,_,t,u⟩ := h 0 le_rfl
  refine ⟨senal y,?_,t,fun s=>(u y).mpr rfl (flecha s y)⟩
  intro x v
  exact excepto (fun e=>v ⟨j+0,e⟩)

end CodexBAvocetasCortesEnCadaProgresion
#print axioms CodexBAvocetasCortesEnCadaProgresion.tramos
#print axioms CodexBAvocetasCortesEnCadaProgresion.ninguna
