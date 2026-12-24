import CodexBAvocetasDosQuintosDeExponente

/- Codex B · R856 · Avocetas. Criterio finito a cada altura con tolerancia exponencial al número de inicios fallidos. El plazo y la disposición de los huecos se pueden elegir de nuevo en cada altura. -/
namespace CodexBAvocetasElAmarreToleraHuecosExponenciales
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta tablero)
open CodexBAvocetasCobertura (todos_los_niveles)
open CodexBAvocetasContarLosTramosSinReunion (inicio vacios ninguno)
open CodexBAvocetasCuantosHuecosQuedanParaSiempre (sin_amarre cota)
open CodexBAvocetasDosQuintosDeExponente (distingue)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a m d L q : ℕ}

def acepta (a m L d q : ℕ) := decide ((vacios a m L d q).card^5≤4^d)

theorem admite (h : tablero a m L d q=true) : acepta a m L d q=true := by
  simp [acepta,(ninguno ..).mp h]

theorem limite (g : ¬Collatz) (p : 0<m) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∀ q, acepta a m L d q=false := by
  obtain ⟨C,K,f⟩ := cota g p a L
  refine ⟨C+(25^5*4)*K^5+1,fun d l q=>?_⟩
  exact decide_eq_false (not_le_of_gt (distingue (f d (by omega) q) (by omega)))

theorem criterio (p : 0<m) (a L : ℕ) :
    Collatz ↔ ∀ H, ∃ d≥H, ∃ q, acepta a m L d q=true := by
  constructor
  · intro g H
    obtain ⟨q,h⟩ := todos_los_niveles p g a L H
    exact ⟨H,le_rfl,q,admite h⟩
  intro b
  by_contra g
  obtain ⟨H,t⟩ := limite g p a L
  obtain ⟨d,v,q,e⟩ := b H
  exact Bool.false_ne_true ((t d v q).symm.trans e)

theorem margen (p : 0<m) (a L : ℕ) :
    Collatz ↔ ∀ K H, ∃ d≥H, ∃ q, K*25^d*(vacios a m L d q).card<33^d := by
  constructor
  · intro g K H
    obtain ⟨q,h⟩ := todos_los_niveles p g a L H
    refine ⟨H,le_rfl,q,?_⟩
    rw [(ninguno ..).mp h,card_empty,mul_zero]
    positivity
  intro b
  by_contra g
  obtain ⟨C,K,f⟩ := cota g p a L
  obtain ⟨d,u,q,e⟩ := b K C
  exact e.not_ge (f d u q)

end CodexBAvocetasElAmarreToleraHuecosExponenciales
#print axioms CodexBAvocetasElAmarreToleraHuecosExponenciales.admite
#print axioms CodexBAvocetasElAmarreToleraHuecosExponenciales.limite
#print axioms CodexBAvocetasElAmarreToleraHuecosExponenciales.criterio
#print axioms CodexBAvocetasElAmarreToleraHuecosExponenciales.margen
