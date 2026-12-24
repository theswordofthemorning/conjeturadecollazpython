import CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada

/- Codex B · R2032 · Avocetas. Si los dos recorridos ya compartían pasos al llegar, se apartan esos pasos. Inmediatamente antes de la parte común hay un final de la lista, en el recorrido del rival dado. -/
namespace CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista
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

def Final (E F n d k x : ℕ) :=
    ∃p r q z,p+r<k ∧ n≤z ∧ (p+r≤d → z=ultimo d (p+r) n) ∧
      Llega E F r q z (ultimo k (p+r) x) ∧
      ∀s≤min p d,ultimo k s x=ultimo d s n

theorem alinea (a : Alinea n d k x D y) (v : x<n) (c : Unica E) (f : Cola E F) :
    Final E F n d k x := by
  obtain ⟨L,j,l,t,_,u,⟨α,w⟩,g⟩ := corte a v
  rw [u] at g
  obtain ⟨m,b,w₁,h₁,b₁⟩ := primera w g
  obtain ⟨i,q,_,e,_,z⟩ := llega c f w₁ h₁ b₁ (by omega) (by omega)
  have p : L-m+(m-i)=L-i := by omega
  have d₁ := a.1
  rw [←u,mueve l.le (by omega),mueve (show L≤D by omega) (by omega)] at z
  rw [←p] at z
  exact ⟨L-m,m-i,q,_,by omega,a.2.2.2.2.1 _ (by omega),
    fun t=>a.2.2.2.2.2 _ (by omega),z,siguen a (by omega) z⟩

end CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista
#print axioms CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista.alinea
