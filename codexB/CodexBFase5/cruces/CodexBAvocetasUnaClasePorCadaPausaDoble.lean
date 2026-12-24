import CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios

/- Codex B · R1644 · Avocetas. Las entradas de un período que provienen de cambios están en biyección con las posiciones de pausa doble. -/
namespace CodexBAvocetasUnaClasePorCadaPausaDoble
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

theorem indice (g : t∈dobles (d+1)) : t≤d ∧ Doble t :=
  ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp g).1),(mem_filter.mp g).2⟩

theorem cuenta (d : ℕ) : (dobles (d+1)).card=(extras d).card := by
  have h (t : ℕ) (g : t∈dobles (d+1)) :=
    hay_cambio (indice g).1 (indice g).2.1
  choose f v u using h
  refine card_bij f ?_ ?_ ?_
  · intro t g
    exact mem_filter.mpr ⟨mem_range.mpr (v t g),t,(indice g).1,(indice g).2,u t g⟩
  · intro t g r l e
    exact fecha (show Cambio d t (f r l) by rw [←e];exact u t g) (u r l)
      (indice g).1 (indice l).1
  intro b c
  obtain ⟨e,t,l,p,g⟩ := mem_filter.mp c
  have i : t∈dobles (d+1) := mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩
  exact ⟨t,i,((unica_clase (u t i)).mp g).eq_of_lt_of_lt (v t i) (mem_range.mp e)⟩

theorem maximas (h : Extrema d a) : Extrema d b ↔ a≡b [MOD 2^(d+1)] := by
  constructor
  · intro t
    exact (clase h (previa t.1)).mp (le_antisymm (domina_coste t (previa h.1))
      (domina_coste h (previa t.1)))
  exact traslada h

theorem cuantas_altas (h : Extrema (j+1) a) :
    (altas j a).card=1+(if Pausa j then 1 else 0) := by
  obtain ⟨x,u,v⟩ := hay (j+1)
  change x<2^(j+2) at u
  have unico (b : ℕ) (t : b<2^(j+2)) : Extrema (j+1) b ↔ b=x :=
    ⟨fun y=>((maximas v).mp y).eq_of_lt_of_lt u t |>.symm,fun e=>e.symm ▸ v⟩
  by_cases p : Pausa j
  · obtain ⟨y,r,s⟩ := existe_segunda p
    have otro (b : ℕ) (t : b<2^(j+2)) : Segunda j b ↔ b=y :=
      ⟨fun z=>((una_clase s).mp z).eq_of_lt_of_lt r t |>.symm,fun e=>e.symm ▸ s⟩
    have d : x≠y := by
      intro e
      subst y
      exact distintas v s (Nat.ModEq.refl _)
    have w : altas j a={x,y} := by
      ext b
      simp only [altas,mem_filter,mem_range,caracterizacion h,mem_insert,mem_singleton]
      by_cases l : b<2^(j+2)
      · simp [l,unico b l,otro b l]
      simp [l,show b≠x by omega,show b≠y by omega]
    simp [w,d,p]
  have w : altas j a={x} := by
    ext b
    have z : ¬Segunda j b := fun e=>p e.1
    simp only [altas,mem_filter,mem_range,caracterizacion h,mem_singleton,z,or_false]
    exact ⟨fun t=>(unico b t.1).mp t.2,fun e=>e.symm ▸ And.intro u v⟩
  simp [w,p]

end CodexBAvocetasUnaClasePorCadaPausaDoble
#print axioms CodexBAvocetasUnaClasePorCadaPausaDoble.indice
#print axioms CodexBAvocetasUnaClasePorCadaPausaDoble.cuenta
#print axioms CodexBAvocetasUnaClasePorCadaPausaDoble.maximas
#print axioms CodexBAvocetasUnaClasePorCadaPausaDoble.cuantas_altas
