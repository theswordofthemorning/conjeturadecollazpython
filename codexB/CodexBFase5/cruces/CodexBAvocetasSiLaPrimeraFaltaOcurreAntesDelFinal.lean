import CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior

/- Codex B · R1640 · Avocetas. Cuando el exceso comienza en una fecha interior, el único peso distinto y la pérdida identifican el intercambio y las dos pausas. -/
namespace CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal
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

theorem cambio (h : Extrema d a) (v : Octavo d a b) (l : t+1<d)
    (p : Pausa t) (w : peso (t+1) b=minimo (t+1)+1) :
    Cambio d t b := by
  have y := pesa h.1 p (by omega) w
  intro i f
  rcases le_or_gt i d with u|u
  · rw [perfil,ite_eq_left u]
    by_cases g : i=t+1
    · rw [g,ite_eq_left rfl,w]
    rw [ite_eq_right g,add_zero,sola h v l y u g]
  rw [perfil,ite_eq_right (by omega),ite_eq_right (by omega),
    show i=d+1 by omega,partes,ultimo_impar h v l y,sola h v l y le_rfl l.ne']

theorem requiere (h : Extrema d a) (v : Octavo d a b) (l : t≤d)
    (g : Cambio d t b) (p : Pausa t ∨ t=d) : Doble t := by
  have c : coste (d+1) a-coste (d+1) b=inversa t a/3 := by
    rcases p with u|rfl
    · exact exacta h u l g
    exact borde h g
  exact (valor (h.1 t l)).mpr (by linarith only [v.2,c])

theorem interior_primero (h : Extrema (j+1) a) (v : Octavo (j+1) a b) (f : ¬Ras j b) :
    ∃t<j,Doble t ∧ Cambio (j+1) t b := by
  have u : Previa (j+1) b := fun i t=>v.1 i (by omega)
  obtain ⟨t,l,_,p,w⟩ := empieza u f
  have g := cambio h v (by omega) p w
  exact ⟨t,l,requiere h v (by omega) g (.inl p),g⟩

end CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal
#print axioms CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal.cambio
#print axioms CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal.requiere
#print axioms CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal.interior_primero
