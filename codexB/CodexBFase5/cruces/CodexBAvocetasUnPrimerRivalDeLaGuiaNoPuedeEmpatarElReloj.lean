import CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia

/- Codex B · R1895 · Avocetas. La guía no se puede vencer por desempate del origen a reloj igual. Todos los prefijos del rival más temprano son firmes. -/
namespace CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras limite)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa inferior compatible)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite multiplo)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa (baja sube incompatibles resultado)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro (gana)
open CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada (registros)
open CodexBAvocetasUnPlazoUniformeSiFallaElCertificado (plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Exactos Plazos SinAtajo ConAtajo bifurca alternativas consecuencia)
open CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord (nuevo mayor arrastra propaga)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (misma_lectura guias adelanta al_menos antes)
open CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia (arriba replica ocasion equivalente)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (domina)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)

theorem firme (m : Inicial n d k x) : Previa (k+1) x := by
  intro i u
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ u)
  by_contra! z
  have p : 0< i := by
    by_contra! h
    rw [show i=0 by omega,peso] at z
    omega
  apply m.2 s (by omega)
  refine ⟨iterar i x,by rw [←sumar,m.1.1],Or.inl ?_⟩
  have l := inferior m.1
  rw [pow_add,suma,pow_add] at l
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso i x)
  calc
    _ < 2^i*(2^s*3^peso d n) := Nat.mul_lt_mul_of_pos_right z (by positivity)
    _ = _ := (mul_assoc ..).symm
    _ ≤ _ := l
    _ = _ := by ring

theorem coste_menor (h : Ras d n) (a : Previa (d+1) x)
    (v : peso d x=peso d n) : coste d x≤coste d n := by
  have p := sum_le_sum (s:=range d) (fun _ t=>domina h a (mem_range.mp t).le)
  have g : inversa d x=inversa d n := by rw [inversa,inversa,v]
  linarith only [g,p,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma d n,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma d x]

theorem igualdad (h : Ras d n) (m : Inicial n d d x) : False := by
  have w := compatible m
  have a := coste_menor h (firme m) w
  have e := exacto d x
  rw [m.1.1,show inversa d x=inversa d n by rw [inversa,inversa,w]] at e
  have z : x<n := by
    have v := m.1.2
    rw [w] at v
    exact (v.resolve_left (lt_irrefl _)).2
  have y : (x:ℚ)<n := by exact_mod_cast z
  linarith only [y,a,e,exacto d n]

end CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj
#print axioms CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.firme
#print axioms CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.coste_menor
#print axioms CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.igualdad
