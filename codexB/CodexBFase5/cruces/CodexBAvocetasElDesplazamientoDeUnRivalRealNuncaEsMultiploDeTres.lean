import CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun

/- Codex B · R2034 · Avocetas. Un tramo que sube usa algún paso impar. Desde entonces la visita no puede ser múltiplo de tres. El mismo descarte vale al entrar en la matriz con ventaja de peso. -/
namespace CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres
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

open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (visita)
open CodexBAvocetasLaFirmaDelSufijo (partes)

theorem ternario (b : iterar i x%3=0) :
    peso i x=0 ∧ iterar i x≤x := by
  induction i with
  | zero => simp [peso,iterar]
  | succ i ih =>
    rw [visita,T] at b
    split at b
    · rename_i t
      obtain ⟨e,g⟩ := ih (by omega)
      rw [visita,T,ite_eq_left t,partes,t,e]
      omega
    omega

theorem descarta (a : Llega E F r q z (iterar i x))
    (p : x<z ∨ 0<peso i x) : q%3≠0 := by
  intro h
  have e := a.2
  rw [rival,pow_succ,mul_comm _ 3,mul_assoc] at e
  obtain ⟨b,m⟩ := ternario (show iterar i x%3=0 by omega)
  have t := Nat.le_mul_of_pos_left z (by positivity : 0<3^E)
  omega

theorem arriba (p : x<n) (a : n≤z) (h : Llega E F r q z (ultimo k s x)) :
    q%3≠0 := descarta h (Or.inl (p.trans_le a))

end CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres
#print axioms CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres.ternario
#print axioms CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres.descarta
#print axioms CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres.arriba
