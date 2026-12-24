import CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos

/- Codex B · R2031 · Avocetas. La igualdad alcanzada en el último tramo se conserva hasta el final de los dos relojes. Se cuentan los pasos desde el destino. -/
namespace CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada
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

theorem mueve (a : L≤d) (b : i≤L) :
    iterar i (ultimo d L n)=ultimo d (L-i) n := by
  rw [ultimo,←sumar,ultimo,show d-L+i=d-(L-i) by omega]

theorem despues (l : p≤k) (a : p≤D) (e : ultimo k p x=ultimo D p y) (t : s≤p) :
    ultimo k s x=ultimo D s y := by
  have v := congrArg (iterar (p-s)) e
  rwa [mueve l (by omega),mueve a (by omega),show p-(p-s)=s by omega] at v

theorem siguen (z : Alinea n d k x D y) (b : p+r≤k)
    (t : Llega E F r q (ultimo D (p+r) y) (ultimo k (p+r) x)) :
    ∀s≤min p d,ultimo k s x=ultimo d s n := by
  have l := z.1
  have e := (corta_pareja t).2.2.2.1
  rw [mueve (show p+r≤D by omega) (by omega),mueve b (by omega),Nat.add_sub_cancel] at e
  intro s a
  rw [←z.2.2.2.2.2 s (by omega)]
  exact despues (by omega) (by omega) e.symm (by omega)

end CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada
#print axioms CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada.mueve
#print axioms CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada.despues
#print axioms CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada.siguen
