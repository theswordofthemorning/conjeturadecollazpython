import CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes

/- Codex B · R1639 · Avocetas. Si el primer exceso se presenta antes de la penúltima fecha, los demás pesos anteriores al paso final quedan en su mínimo. -/
namespace CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior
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

theorem cota (h : Extrema d a) (v : Octavo d a b) :
    6*(∑i ∈ range d,diferencia i a b)+2*diferencia d a b<3 := by
  linarith only [v.2,desglose h b,final_cualquiera d b]

theorem sola (h : Extrema d a) (v : Octavo d a b) (l : k<d)
    (p : 4<9*diferencia k a b) (u : i≤d) (g : i≠k) : peso i b=minimo i := by
  have t (j : ℕ) (s : j∈range d) := positiva_dif h.1 v.1 (mem_range.mp s).le
  refine le_antisymm (le_of_not_gt fun r=>?_) (limite v.1 (by omega))
  have f : 2≤9*diferencia i a b := resta h.1 u r
  have z := cota h v
  rcases lt_or_eq_of_le u with q|rfl
  · have b₁ : {i,k}⊆range d := by
      intro j e
      rcases mem_insert.mp e with e|e
      · exact e.symm ▸ mem_range.mpr q
      exact (mem_singleton.mp e).symm ▸ mem_range.mpr l
    have w := sum_le_sum_of_subset_of_nonneg (f:=fun j=>diferencia j a b)
      b₁ (fun j s _=>t j s)
    rw [sum_pair g] at w
    linarith only [w,p,f,z,positiva_dif h.1 v.1 le_rfl]
  have w := single_le_sum (f:=fun j=>diferencia j a b) t (mem_range.mpr l)
  linarith only [w,p,f,z]

theorem ultimo_impar (h : Extrema d a) (v : Octavo d a b) (l : k<d)
    (p : 4<9*diferencia k a b) : iterar d b%2=1 := by
  have q := sola h v l p le_rfl l.ne'
  have r : 1≤3*inversa d b := by
    rw [inversa,q,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast abajo_min d
  rcases Nat.mod_two_eq_zero_or_one (iterar d b) with e|e
  · have t (j : ℕ) (s : j∈range d) := positiva_dif h.1 v.1 (mem_range.mp s).le
    have w := single_le_sum (f:=fun j=>diferencia j a b) t (mem_range.mpr l)
    have f := desglose h b
    rw [(par e).2] at f
    linarith only [r,p,w,f,v.2,positiva_dif h.1 v.1 le_rfl]
  exact e

end CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior
#print axioms CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior.cota
#print axioms CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior.sola
#print axioms CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior.ultimo_impar
