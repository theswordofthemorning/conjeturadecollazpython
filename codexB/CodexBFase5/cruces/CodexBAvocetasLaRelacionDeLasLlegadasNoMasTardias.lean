import CodexBAvocetasCompararDosCoordenadasPorUnaLlegada

/- Codex B · R1356 · Avocetas. Se ordenan los posibles encuentros por cuál de los dos relojes es menor. -/
namespace CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (arbol caracteriza)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasSetentaYNueveParaLosReciprocos (total)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans)
open CodexBIdentidad (shortcut)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala normal positiva inicio cociente cola base sube)
open CodexBAvocetasElProductoNormalizadoDePerdices (cota)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto limite cotas positivo)
open CodexBAvocetasCompararDosCoordenadasPorUnaLlegada (hereda misma compara)

def Alcanza (n x : ℕ) := ∃d k, k≤d ∧ iterar k x=iterar d n

theorem refl (n : ℕ) : Alcanza n n := ⟨0,0,le_rfl,rfl⟩

theorem misma_clase (h : Alcanza n x) : Identicos x n := by
  obtain ⟨d,k,_,e⟩ := h
  exact (shortcut ..).mpr ⟨k,d,e⟩

theorem encadena (a : Alcanza n x) (b : Alcanza x y) : Alcanza n y := by
  obtain ⟨d,k,l,t⟩ := a
  obtain ⟨j,m,u,e⟩ := b
  exact ⟨d+j,m+k,by omega,by rw [sumar,e,←sumar,add_comm j k,sumar,t,←sumar]⟩

theorem positiva_x (p : 0<n) (g : Alcanza n x) : 0<x := by
  obtain ⟨d,k,_,e⟩ := g
  by_contra! a
  have t : ∀m, iterar m 0=0 := by
    intro m
    induction m with
    | zero => rw [iterar]
    | succ m ih => rw [iterar,show T 0=0 by rw [T];decide,ih]
  rw [show x=0 by omega,t] at e
  exact (BasesPadres.positivo d n p).ne e

theorem limite_x (p : 0<n) (v : Libre n) (h : Alcanza n x) :
    (x:ℝ)≤punto x :=
  (cotas (positiva_x p h) (hereda v (misma_clase h))).1

end CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias
#print axioms CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.refl
#print axioms CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.misma_clase
#print axioms CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.encadena
#print axioms CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.positiva_x
#print axioms CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.limite_x
