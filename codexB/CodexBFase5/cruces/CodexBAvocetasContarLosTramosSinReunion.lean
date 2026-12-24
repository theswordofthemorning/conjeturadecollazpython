import CodexBAvocetasHuecosQueNingunRelojTapa
import CodexBAvocetasCobertura

/- Codex B · R847 · Avocetas. Se cuenta cada inicio válido que queda sin amarre a plazo q. Si hubiera dos clases, un mismo conjunto de tramos disjuntos fallaría simultáneamente a todos los plazos. -/
namespace CodexBAvocetasContarLosTramosSinReunion
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasCuatroPorImpar (ceros unidad positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo
variable {j t w v y k : ℕ}

open CodexBElMismoMargenParaBloquesEnteros (Lote acceso)
open CodexBUnaFranjaParaTodosLosPrefijos (cabe)
open CodexBDosPrefijosEnCualquierProgresion (recorta)
variable {a m L s H d i b c : ℕ}

open CodexBAvocetasUnaFranjaPorCadaAntecesor (Tramo distribuye separados)
variable {N M : ℕ} {P Q : ℕ → Prop}

open CodexBAvocetasTramosDisjuntosDelTablero (Tramos recoge debilita)
open CodexBAvocetasUnaEleccionPorCuatroPasos (pascal centro)
open CodexBAvocetasColumnas (Invariantes Distingue columnas)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasFranjas (lectura coloca)
open CodexBAvocetasHuecosAcotadosEntreLosPesos (ambas)
variable {n W B r : ℕ} {G : Tabla} {e : Bool}

open CodexBAvocetasTramosEnUnaFibraTernaria (Salida binomial)

open CodexBAvocetasDosParidadesEnMuchosTramos (distintos)
open CodexBAvocetasParidad (elige estable extremo bit)
open CodexBAvocetasPreguntas (numero marca separa conserva)
open CodexBAvocetasParejas (Empareja paridad)
open IgualdadIdentitaria (Collatz)
variable {x : ℕ} {S : Finset ℕ}

open CodexBAvocetasHuecosQueNingunRelojTapa (huecos)
open CodexBAvocetasDecision (acierta tablero exacto partida)
open CodexBAvocetasCobertura (todos_los_niveles)
variable {q : ℕ}

def vacios (a m L d q : ℕ) := (range (2^d)).filter fun i=>
  0 < i ∧ i+L<2^d ∧ ∀ k≤L, acierta q (numero a m d (i+k))=false

theorem inicio (a m L d q i : ℕ) : i∈vacios a m L d q ↔
    0 < i ∧ i+L<2^d ∧ ∀ k≤L, acierta q (numero a m d (i+k))=false := by
  rw [vacios,mem_filter,mem_range]
  exact ⟨And.right,fun h=>⟨by have := h.2.1;omega,h⟩⟩

theorem ninguno (a m L d q : ℕ) :
    tablero a m L d q=true ↔ vacios a m L d q=∅ := by
  rw [exacto,eq_empty_iff_forall_notMem]
  constructor
  · intro g i e
    obtain ⟨u,v,h⟩ := (inicio ..).mp e
    obtain ⟨k,l,o⟩ := g i u v
    exact Bool.false_ne_true ((h k l).symm.trans ((CodexBAvocetasDecision.lectura ..).mpr o))
  intro h i u v
  by_contra b
  exact h i ((inicio ..).mpr ⟨u,v,fun k l=>Bool.eq_false_iff.mpr
    (fun e=>b ⟨k,l,(CodexBAvocetasDecision.lectura ..).mp e⟩)⟩)

theorem comunes (g : ¬Collatz) (p : 0<m) (a L : ℕ) :
    ∃ C, ∀ d t, 4*t+C≤d → ∃ U : Finset ℕ, t.choose (t/2)≤U.card ∧
      (∀ i∈U, ∀ j∈U, i≠j → i+L<j ∨ j+L < i) ∧ ∀ q, U⊆vacios a m L d q := by
  obtain ⟨C,h⟩ := huecos g p (by simp : Finset.Nonempty {0,1,2,3}) a L
  refine ⟨C,fun d t l=>?_⟩
  obtain ⟨U,c,u,v⟩ := h d t l
  refine ⟨U,c,v,fun q i b=>(inicio ..).mpr ⟨(u i b).1,(u i b).2.1,?_⟩⟩
  intro k z
  apply Bool.eq_false_iff.mpr
  intro o
  obtain ⟨r,l',e⟩ := (CodexBAvocetasDecision.lectura ..).mp o
  exact (u i b).2.2 k z (partida l' e)

end CodexBAvocetasContarLosTramosSinReunion
#print axioms CodexBAvocetasContarLosTramosSinReunion.inicio
#print axioms CodexBAvocetasContarLosTramosSinReunion.ninguno
#print axioms CodexBAvocetasContarLosTramosSinReunion.comunes
