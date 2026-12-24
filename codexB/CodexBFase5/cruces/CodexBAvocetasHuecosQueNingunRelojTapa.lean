import CodexBAvocetasDosParidadesEnMuchosTramos
import CodexBAvocetasParejas

/- Codex B · R846 · Avocetas. Una sola clase fuerza muchos tramos de cada paridad para cualquier selección finita no vacía. Los de paridad impar excluyen todas las parejas, también sin límite de tiempo. -/
namespace CodexBAvocetasHuecosQueNingunRelojTapa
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

theorem paridades (g : ¬Collatz) (u : 0<x) (p : 0<m) (h : S.Nonempty) (a L : ℕ) :
    ∃ C, ∀ d t, 4*t+C≤d → ∀ e, Tramos d L (t.choose (t/2))
      (fun i=>bit S x a m d i=e) := by
  have v := extremo (S.max'_mem h) (separa g u)
  obtain ⟨C,f⟩ := distintos (estable S (conserva x)) v p a L
  refine ⟨C,fun d t l e=>debilita (f d t l e) le_rfl ?_⟩
  intro i b
  exact (CodexBAvocetasParidad.cuenta (fun j k=>S.le_max' j k)
    (marca x) a m d i).symm.trans b

theorem huecos (g : ¬Collatz) (p : 0<m) (h : S.Nonempty) (a L : ℕ) :
    ∃ C, ∀ d t, 4*t+C≤d → Tramos d L (t.choose (t/2))
      (fun i=>¬Empareja (numero a m d i) S) := by
  obtain ⟨C,f⟩ := paridades g (by decide : 0<1) p h a L
  refine ⟨C,fun d t l=>debilita (f d t l true) le_rfl ?_⟩
  intro i b z
  exact Bool.false_ne_true ((paridad z 1).symm.trans b)

end CodexBAvocetasHuecosQueNingunRelojTapa
#print axioms CodexBAvocetasHuecosQueNingunRelojTapa.paridades
#print axioms CodexBAvocetasHuecosQueNingunRelojTapa.huecos
