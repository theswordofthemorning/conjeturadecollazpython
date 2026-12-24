import CodexBAvocetasUnaClasePorCadaPausaDoble

/- Codex B · R1645 · Avocetas. Las clases binarias a distancia estrictamente menor que un octavo del coste máximo se cuentan con tres pesos y el indicador de la pausa final. -/
namespace CodexBAvocetasTresPesosCuentanTodaLaFranja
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
open CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar (cambia_fin cambia_dos opciones)
open CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo (octavo)
open scoped Classical
open CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios (altas extras clases separa sin_choque union_formas fecha)
open CodexBAvocetasUnaClasePorCadaPausaDoble (cuenta cuantas_altas)

theorem descompone (h : Extrema (j+1) a) :
    (clases (j+1) a).card=1+(if Pausa j then 1 else 0)+(dobles (j+2)).card := by
  rw [union_formas h,card_union_of_disjoint (sin_choque h),cuantas_altas h,cuenta]

theorem tres_pesos (h : Extrema (j+1) a) :
    (clases (j+1) a).card+minimo (j+2)+minimo (j+3)+minimo (j+4)=
    2*(j+2)+4+(if Pausa j then 1 else 0) := by
  rw [descompone h]
  have c : (dobles (j+2)).card+minimo (j+2)+minimo (j+3)+minimo (j+4)=2*(j+2)+3 :=
    cuantos (j+2)
  omega

end CodexBAvocetasTresPesosCuentanTodaLaFranja
#print axioms CodexBAvocetasTresPesosCuentanTodaLaFranja.descompone
#print axioms CodexBAvocetasTresPesosCuentanTodaLaFranja.tres_pesos
