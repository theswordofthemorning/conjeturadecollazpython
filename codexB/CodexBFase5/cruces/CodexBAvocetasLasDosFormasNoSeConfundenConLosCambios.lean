import CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo

/- Codex B · R1643 · Avocetas. La clase máxima y la secundaria son disjuntas de cada intercambio. La fecha del intercambio se recupera del peso alterado. -/
namespace CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios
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

noncomputable def altas (j a : ℕ) := (range (2^(j+2))).filter (Cerca j a)
noncomputable def extras (d : ℕ) := (range (2^(d+1))).filter (fun b=>∃t≤d,Doble t ∧ Cambio d t b)
noncomputable def clases (d a : ℕ) := (range (2^(d+1))).filter (Octavo d a)

theorem separa (h : Extrema d a) (g : Cambio d t b) (l : t≤d) (p : Pausa t) :
    1<9*(coste (d+1) a-coste (d+1) b) := by
  rw [exacta h p l g]
  have r : Ras t a := fun i u=>h.1 i (by omega)
  linarith only [(intervalo r p).1]

theorem sin_choque (h : Extrema (j+1) a) : Disjoint (altas j a) (extras (j+1)) := by
  rw [disjoint_left]
  intro b v u
  obtain ⟨t,l,p,g⟩ := (mem_filter.mp u).2
  linarith only [separa h g l p.1,(mem_filter.mp v).2.2]

theorem union_formas (h : Extrema (j+1) a) : clases (j+1) a=altas j a ∪ extras (j+1) := by
  ext b
  simp only [clases,altas,extras,mem_filter,mem_union,octavo h,caracterizacion h]
  tauto

theorem orden (x : Cambio d t b) (y : Cambio d u b) (l : t<u) (p : u≤d) : False := by
  have r := prefijo x (i:=t+1) (by omega)
  have s := prefijo y (i:=t+1) (by omega)
  rw [ite_eq_left rfl] at r
  rw [ite_eq_right (by omega)] at s
  omega

theorem fecha (x : Cambio d t b) (y : Cambio d u b) (l : t≤d) (p : u≤d) : t=u :=
  le_antisymm (le_of_not_gt fun b=>orden y x b l) (le_of_not_gt fun b=>orden x y b p)

end CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios
#print axioms CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.separa
#print axioms CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.sin_choque
#print axioms CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.union_formas
#print axioms CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.orden
#print axioms CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.fecha
