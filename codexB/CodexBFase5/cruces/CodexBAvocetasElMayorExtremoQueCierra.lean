import CodexBAvocetasLaColumnaQueImpideCerrar

/- Codex B · R1468 · Avocetas. Para cada fecha hay un mayor extremo cerrado. Basta buscar entre cero y dos elevado al máximo de cuatro y la fecha. -/
namespace CodexBAvocetasElMayorExtremoQueCierra
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja sucesor tramo acorta)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLosGanadoresDeLaSalida (mejor retrocede alta origen sigue)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo antes salida pleno)
open CodexBAvocetasUnaDivisionDespuesDeLaRacha (extra)

theorem futuro (h : Completo L d) (l : d≤j) : Completo L j :=
  fun n p a k=>crece l (h n p a k)

theorem finito (t : Completo L d) : L<2^(max 4 d) := by
  have a := CodexBAvocetasLaColumnaQueImpideCerrar.cota (le_max_left ..) (futuro t (le_max_right ..))
  omega

open Classical in
noncomputable def cerrados (d : ℕ) := (range (2^(max 4 d))).filter (fun L=>Completo L d)

theorem esta : L∈cerrados d ↔ Completo L d := by
  classical
  rw [cerrados,mem_filter,mem_range]
  exact ⟨And.right,fun a=>⟨finito a,a⟩⟩

theorem hay (d : ℕ) : (cerrados d).Nonempty :=
  ⟨0,esta.mpr (fun _ p b=>False.elim (by omega))⟩

noncomputable def mayor (d : ℕ) := (cerrados d).max' (hay d)

theorem logrado (d : ℕ) : Completo (mayor d) d := esta.mp (max'_mem ..)

theorem manda (h : Completo L d) : L≤mayor d := le_max' _ _ (esta.mpr h)

theorem crece (l : d≤j) : mayor d≤mayor j := manda (futuro (logrado d) l)

end CodexBAvocetasElMayorExtremoQueCierra
#print axioms CodexBAvocetasElMayorExtremoQueCierra.futuro
#print axioms CodexBAvocetasElMayorExtremoQueCierra.finito
#print axioms CodexBAvocetasElMayorExtremoQueCierra.esta
#print axioms CodexBAvocetasElMayorExtremoQueCierra.hay
#print axioms CodexBAvocetasElMayorExtremoQueCierra.logrado
#print axioms CodexBAvocetasElMayorExtremoQueCierra.manda
#print axioms CodexBAvocetasElMayorExtremoQueCierra.crece
