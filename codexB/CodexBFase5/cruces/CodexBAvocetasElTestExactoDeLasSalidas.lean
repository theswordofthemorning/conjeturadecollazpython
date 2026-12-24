import CodexBAvocetasBastaElPrimerPasoQueSale

/- Codex B · R1461 · Avocetas. Para excluir fugas desde el intervalo basta y hace falta una reunión adelantada con la base desde cada salida inmediata. -/
namespace CodexBAvocetasElTestExactoDeLasSalidas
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

theorem pasa (t : Sale L y) (h : menor d y≤L) :
    ∃x, 0<x ∧ x≤L ∧ ∃k≤d,iterar k x=iterar d y := by
  obtain ⟨k,u,e⟩ := llega d y
  exact ⟨_,positiva_x (lt_of_le_of_lt (Nat.zero_le _) t.1) ⟨d,k,u,e⟩,h,k,u,e⟩

theorem necesario (h : Completo L (d+1)) (t : Sale L y) : ¬Vence d y := by
  intro a
  exact t.1.not_ge (((gana ..).mp a).ge.trans ((pocos ..).mp h _ t))

theorem sin_plazo (L : ℕ) :
    (∀n,0<n → n≤L → ¬Libre n) ↔ ∀y,Sale L y → minimo y≤L := by
  rw [←cero,←sin_fuga]
  constructor
  · rintro ⟨d,h⟩ y a
    have u : Completo L (d+1) := fun n p l j=>crece (Nat.le_succ d) (h n p l j)
    obtain ⟨x,_,b,k,t,e⟩ := pasa a ((pocos ..).mp u _ a)
    exact (acota ⟨d,k,t,e⟩).trans b
  intro a
  apply sin_fuga.mpr
  apply cero.mpr
  apply (CodexBAvocetasLaUnionExactaDeLosIntervalos.anterior L).mpr
  intro n p b _
  rcases le_or_gt (T n) L with t|t
  · exact (acota (CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.refl (T n))).trans t
  exact a _ (CodexBAvocetasBastaElPrimerPasoQueSale.impar p b t)

theorem cota (L : ℕ) :
    (∀n,0<n → n≤L → ¬Libre n) ↔ ∃d,∀y,Sale L y → menor d y≤L := by
  rw [←cero,←sin_fuga]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,(pocos ..).mp (fun n p l j=>crece (Nat.le_succ d) (h n p l j))⟩
  exact fun ⟨_,h⟩=>⟨_,(pocos ..).mpr h⟩

end CodexBAvocetasElTestExactoDeLasSalidas
#print axioms CodexBAvocetasElTestExactoDeLasSalidas.pasa
#print axioms CodexBAvocetasElTestExactoDeLasSalidas.necesario
#print axioms CodexBAvocetasElTestExactoDeLasSalidas.sin_plazo
#print axioms CodexBAvocetasElTestExactoDeLasSalidas.cota
