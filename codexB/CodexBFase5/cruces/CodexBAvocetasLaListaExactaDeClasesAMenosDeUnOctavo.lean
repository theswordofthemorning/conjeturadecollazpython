import CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar

/- Codex B · R1642 · Avocetas. En la nueva franja sólo entran la máxima, la segunda de las pausas y una clase por cada posición con dos pausas a distancia dos. -/
namespace CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo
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

theorem octavo (h : Extrema (j+1) a) :
    Octavo (j+1) a b ↔ Extrema (j+1) b ∨ Segunda j b ∨
      ∃t≤j+1,Doble t ∧ Cambio (j+1) t b := by
  constructor
  · intro v
    by_cases u : Ras j b
    · rcases Nat.mod_two_eq_zero_or_one (iterar (j+1) b) with e|e
      · right;right
        rcases opciones u v.1 with z|⟨p,l⟩
        · have g := cambia_fin z e
          exact ⟨_,le_rfl,requiere h v le_rfl g (.inr rfl),g⟩
        have g := cambia_dos u p l e
        exact ⟨_,by omega,requiere h v (by omega) g (.inl p),g⟩
      rcases opciones u v.1 with z|⟨p,l⟩
      · exact .inl ⟨z,e⟩
      exact .inr (.inl ⟨p,u,l,e⟩)
    obtain ⟨t,l,p,g⟩ := interior_primero h v u
    exact .inr (.inr ⟨t,by omega,p,g⟩)
  rintro (g|g|⟨t,l,p,g⟩)
  · exact ⟨previa g.1,by linarith only [domina_coste g (previa h.1)]⟩
  · exact ⟨previa_segunda g,by linarith only [(dos_lados h g).2]⟩
  refine ⟨valida g,?_⟩
  rw [exacta h p.1 l g]
  linarith only [(valor (h.1 t l)).mp p]

end CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo
#print axioms CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo.octavo
