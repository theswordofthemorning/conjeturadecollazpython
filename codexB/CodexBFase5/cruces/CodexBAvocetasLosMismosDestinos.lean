import CodexBAvocetasEscaparDeTodoPrefijo

/- Codex B · R958 · Avocetas. La señal de llegar a 1 por H lee exactamente la llegada del argumento 4x menos 1 por el mapa clásico. Se transportan a H los bloques de R502. -/
namespace CodexBAvocetasLosMismosDestinos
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
theorem lecturaH (p : 0<x) : Visita x 1 ↔ LlegaA1 (4*x-1) := by
  constructor
  · rintro ⟨k,b⟩
    rw [←clase,seis (conserva 1) p,via (todas (conserva 1)) k x,b,primera (conserva 1)]
  intro c
  obtain ⟨f,u,t⟩ := (exactas _).mp llegada
  apply (lectura ..).mp
  rw [←t,←seis u p,u ((llega_a_1_iff _).mp c),←primera u,t,si_misma]

theorem muchas (p : 0<m) (q : 0<b) (a r n z : ℕ) :
    ∃ j>z, r≡j [MOD b] ∧ ∀ i≤n, Visita (a+m*(j+i)) 1 := by
  obtain ⟨j,h,v,c⟩ := bloque (by decide : 0<1) (Nat.mul_pos (by decide : 0<4) p)
    q (4*a+4*m*b-1) r n z
  refine ⟨j+b,by omega,v.trans (by unfold Nat.ModEq;rw [Nat.add_mod_right]),?_⟩
  intro i s
  have w := claseDe (c i s)
  unfold linea at w
  apply (lecturaH (by positivity)).mpr
  apply (llega_a_1_iff _).mpr
  have h₁ : 0<4*m*b := by positivity
  rw [show 4*(a+m*(j+b+i))-1=4*a+4*m*b-1+4*m*(j+i) by
    rw [show 4*(a+m*(j+b+i))=4*a+4*m*b+4*m*(j+i) by ring];omega]
  exact identicos_symm w

end CodexBAvocetasLosMismosDestinos
#print axioms CodexBAvocetasLosMismosDestinos.lecturaH
#print axioms CodexBAvocetasLosMismosDestinos.muchas
