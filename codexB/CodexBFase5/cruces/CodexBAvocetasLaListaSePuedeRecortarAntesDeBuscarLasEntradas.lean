import CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun

/- Codex B · R2036 · Avocetas. Las fichas cuyo desplazamiento es múltiplo de tres se descartan simultáneamente para todos los plazos y todas las posiciones anteriores al final. -/
namespace CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas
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
open CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun (cita directa)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (fila)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble (origen)
open CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos (exacta)

def Entrada (M u : ℕ) :=
  ∃a≤M,Activa (a+1) ∧
  ∃j,j%6=4 ∧ 8*j≤3*M ∧
  ∃i r q,0< i ∧ i+r≤M ∧ q%3≠0 ∧
    peso i (fila M a u+j)=peso i (fila M a u)+7 ∧
    Llega 6 131 r q (iterar i (fila M a u)) (iterar i (fila M a u+j))

theorem limpia (M : ℕ) : Plazos (M+1) ↔ Entrada M (origen M) := by
  rw [exacta]
  constructor
  · rintro ⟨a,l,t,j,r,b,i,s,q,z,f,e,y⟩
    exact ⟨a,l,t,j,r,b,i,s,q,z,f,descarta y (Or.inr (by omega)),e,y⟩
  rintro ⟨a,l,t,j,r,b,i,s,q,z,f,_,e,y⟩
  exact ⟨a,l,t,j,r,b,i,s,q,z,f,e,y⟩

end CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas
#print axioms CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas.limpia
