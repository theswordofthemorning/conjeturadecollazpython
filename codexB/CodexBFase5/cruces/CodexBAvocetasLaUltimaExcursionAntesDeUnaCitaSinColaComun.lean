import CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres

/- Codex B · R2035 · Avocetas. La entrada en la ficha ocurre de diez a ciento treinta y un pasos antes de una cita sin cola común. Cuando hay bastante recorrido propio se sabe qué punto de la guía multiplica. -/
namespace CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun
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
open CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun (exige Solo primera_real)
open CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres (arriba ternario descarta)

theorem cita (h : Ras d n) (v : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃H,k≤H ∧ borde H<n ∧ Extremo (H+1) n) (m : Solo n d k x) :
    ∃r q z,10≤r ∧ r≤131 ∧ r<k ∧ n≤z ∧ (r≤d → z=ultimo d r n) ∧
      1093≤q ∧ q≤143793 ∧ q%2=1 ∧ q%3≠0 ∧
      Ficha 6 131 r (z%2^r) q ∧ ultimo k r x=2187*z+q := by
  obtain ⟨r,q,z,l,t,p,w⟩ := primera_real (exige h v e a seis_cota corta_seis) m
  obtain ⟨b,c,_,g,f,u⟩ := final_seis w.1
  exact ⟨r,q,z,b,c,l,t,p,g,f,u,arriba v t w,w.1,w.2⟩

theorem directa (h : Ras d n) (v : x<n) (e : iterar k x=iterar d n)
    (a : k≤d) (m : Solo n d k x) :
    ∃r q,10≤r ∧ r≤131 ∧ r<k ∧ 1093≤q ∧ q≤143793 ∧ q%2=1 ∧ q%3≠0 ∧
      Ficha 6 131 r (ultimo d r n%2^r) q ∧
      ultimo k r x=2187*ultimo d r n+q := by
  obtain ⟨r,q,z,b,c,l,_,g,t⟩ := cita h v e (Or.inl a) m
  rw [g (by omega)] at t
  exact ⟨r,q,b,c,l,t⟩

end CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun
#print axioms CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun.cita
#print axioms CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun.directa
