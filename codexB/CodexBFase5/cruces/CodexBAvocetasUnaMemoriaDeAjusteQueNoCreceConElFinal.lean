import CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes

/- Codex B · R1787 · Avocetas. Para un presupuesto fijo el número de bits libres antes de mirar el final se puede fijar de una vez. -/
namespace CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (subaditivo)
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad restaura)
open CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo (junta_coste escala partida)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (avanza gasto total paso)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (hasta)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En cima cumbre Admisible)
open CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal (guiaLocal Precede coincide_final)
open CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal (evaluacion)
open CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios (Lectura)
open CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer (guia plantilla)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (entorno derecha extremos Grupo)
open CodexBAvocetasLosMismosCortesParaTodosLosFinales (borde)
open CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes (Plano plano)
open CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita (Lista Finales)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate (primera dos tramo largo)
open CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto (Ajustable encuentro fijo ajustable)
open CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate (cambia conserva mejorado anterior)
open CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes (cola permanece asegura)

theorem libera (c : Ajustable B ω) (l : 0<d) (r y : ℕ) :
    Admisible (r+B) d y ω ↔
    ∃z<2^(r+B+d+1),iterar (r+B) z≡y [MOD 2^(d+1)] ∧ En (r+B+d) ω z ∧ Ras r z := by
  refine ⟨?_,fun ⟨z,p,e,t,_⟩=>⟨z,p,e,t⟩⟩
  rintro ⟨y₀,_,e,v⟩
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨z,p,h,g,t⟩ := asegura c
    (show En (r+B+q+1) ω y₀ from by rwa [add_assoc]) (Nat.le_add_right ..)
    (by omega : r+B+q+2≤r+B+(q+1)+1)
  exact ⟨z,p,(g _ _ le_rfl (by omega)).trans e,t _ _ (by omega) le_rfl v,h⟩

theorem lectura (c : Ajustable B ω) (l : 0<d) (r y : ℕ) :
    Admisible (r+B) d y ω ↔ Lectura B d y (guiaLocal r) (fase r) ω := by
  obtain ⟨x,_,h⟩ := existe r
  have e : r+B+d=r+(B+d) := add_assoc ..
  have f : r+B+d+1=r+(B+d+1) := by omega
  rw [libera c l]
  constructor
  · rintro ⟨z,u,p,w,t⟩
    rw [f] at u
    obtain ⟨v,q,rfl⟩ := restaura h t u
    rw [e] at w
    obtain ⟨c,g⟩ := (evaluacion h).mp w
    exact ⟨v,⟨q,(coincide_final (B:=B) (d:=d) rfl r x v).symm.trans p,c⟩,g⟩
  rintro ⟨v,⟨_,p,c⟩,g⟩
  refine ⟨junta r (B+d+1) x v,?_,(coincide_final rfl r x v).trans p,?_,?_⟩
  · rw [f]
    exact (arma ..).1
  · rw [e]
    exact (evaluacion h).mpr ⟨c,g⟩
  exact CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.primera h _ _

theorem ley (c : Ajustable B ω) (l : 0<d) (r y : ℕ) :
    Admisible (r+B) d y ω ↔ Plano B d ω (fase r) y := by
  rw [lectura c l,plantilla]
  rfl

end CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal
#print axioms CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal.libera
#print axioms CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal.lectura
#print axioms CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal.ley
