import CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal

/- Codex B · R1641 · Avocetas. Fijadas las primeras paridades mínimas, la última pareja determina la forma. Una terminación par cambia el último peso propio o el penúltimo. -/
namespace CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min un_tercio resta total)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (balance precio lejos)
open CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas (hasta separacion)
open CodexBAvocetasElCosteDeLasCuatroTerminaciones (mismo par impar dos_pares par_impar impar_par dos_impares)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa Segunda intervalo bit ultimo)
open CodexBAvocetasLosDosRestosDeLaParteSuperior (Cerca cerca forma brecha previa_segunda caracterizacion)
open CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa (prolonga existe_segunda una_clase distintas dos_lados)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno cantidad separadas tres no_juntas aparece retorno)
open CodexBAvocetasDosPausasSeparadasPorDos (Doble dobles triple valor cuantos)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema (perfil Cambio admite hay_cambio unica_clase prefijo fin valida)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia todas salto interior borde exacta)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (Octavo empieza positiva_dif pesa desglose)
open CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior (sola ultimo_impar)
open CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal (cambio requiere interior_primero)

theorem cambia_fin (u : Ras d b) (e : iterar d b%2=0) : Cambio d d b := by
  intro i p
  rcases le_or_gt i d with l|l
  · rw [perfil,ite_eq_left l,ite_eq_right (by omega),add_zero,u i l]
  rw [perfil,ite_eq_right (by omega),ite_eq_left rfl,show i=d+1 by omega,partes,u d le_rfl,e]

theorem cambia_dos (u : Ras j b) (p : Pausa j)
    (l : iterar j b%2=1) (e : iterar (j+1) b%2=0) : Cambio (j+1) j b := by
  intro i f
  rcases le_or_gt i j with a|a
  · rw [perfil,ite_eq_left (by omega),ite_eq_right (by omega),add_zero,u i a]
  rcases le_or_gt i (j+1) with z|z
  · rw [show i=j+1 by omega,perfil,ite_eq_left le_rfl,ite_eq_left rfl,partes,u j le_rfl,l,p]
  rw [show i=j+2 by omega,perfil,ite_eq_right (by omega),ite_eq_right (by omega),partes,partes j b,
      u j le_rfl,l,e,p,add_zero]

theorem opciones (u : Ras j b) (v : Previa (j+2) b) :
    Ras (j+1) b ∨ (Pausa j ∧ iterar j b%2=1) := by
  rcases eq_or_lt_of_le (limite v (show j+1<j+2 by omega)) with r|r
  · left
    intro i t
    rcases le_or_gt i j with l|l
    · exact u i l
    rw [show i=j+1 by omega,r]
  have a := partes j b
  rw [u j le_rfl] at a
  have t := Nat.mod_lt (iterar j b) (by decide : 0<2)
  have y := (siguiente j).1
  exact .inr ⟨by unfold Pausa;omega,by omega⟩

end CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar
#print axioms CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar.cambia_fin
#print axioms CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar.cambia_dos
#print axioms CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar.opciones
