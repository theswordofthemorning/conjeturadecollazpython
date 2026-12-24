import CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista

/- Codex B · R2033 · Avocetas. Si las dos visitas inmediatamente anteriores son distintas, la ficha acaba exactamente en la fecha de la cita. Si la salida propia es demasiado cercana se mantiene la referencia alineada. -/
namespace CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear (Alinea temprana ambos)
open CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival (corte)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (ultimo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo (Cola)
open CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario (rival)
open CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas (Ficha Llega llega corta_pareja)
open CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos (corta_seis final_seis)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N P Q R : ℕ}
open CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada (mueve despues siguen)
open CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista (Final alinea)

theorem exige (h : Ras d n) (v : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃H,k≤H ∧ borde H<n ∧ Extremo (H+1) n)
    (c : Unica E) (f : Cola E F) : Final E F n d k x := by
  rcases a with t|⟨H,t,l,r⟩
  · exact alinea (temprana h t e v) v c f
  obtain ⟨D,y,z⟩ := ambos h e v t l r
  exact alinea z v c f

def Solo (n d k x : ℕ) := 0<d ∧ ultimo k 1 x≠ultimo d 1 n

theorem primera_real (m : Final E F n d k x) (a : Solo n d k x) :
    ∃r q z,r<k ∧ n≤z ∧ (r≤d → z=ultimo d r n) ∧ Llega E F r q z (ultimo k r x) := by
  obtain ⟨p,r,q,z,g,b,t,w,c⟩ := m
  have h := a.1
  have v : p=0 := by
    by_contra! y
    exact a.2 (c 1 (by omega))
  subst p
  simp only [zero_add] at g t w
  exact ⟨r,q,z,g,b,t,w⟩

end CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun
#print axioms CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun.exige
#print axioms CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun.primera_real
