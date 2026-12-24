import CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos

/- Codex B · R1459 · Avocetas. Los extremos que no cierran a fecha d más uno forman la unión de los intervalos de los ganadores de esa fecha. -/
namespace CodexBAvocetasLaUnionExactaDeLosIntervalos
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

theorem hueco (L d : ℕ) :
    Completo L (d+1) ↔ ∀n,0<n → n≤L → Vence (d+1) n → tope d n≤L := by
  rw [criterio,eq_empty_iff_forall_notMem]
  refine ⟨fun h n p b v=>le_of_not_gt (fun l=>h _ (miembro.mpr
    ((tramo ..).mpr ⟨p,b,v,l⟩))),?_⟩
  intro h n a
  obtain ⟨p,b,v,l⟩ := (tramo ..).mp (miembro.mp a)
  exact l.not_ge (h n p b v)

theorem solo_altos (L d : ℕ) :
    Completo L (d+1) ↔
      ∀n, 2*L<3*n+1 → 0<n → n≤L → n%2=1 → Vence (d+1) n → tope d n≤L := by
  refine ⟨fun h _ _ p l _ v=>(hueco ..).mp h _ p l v,?_⟩
  intro h
  apply (hueco ..).mpr
  intro n p b v
  by_contra! g
  have a := CodexBAvocetasQuienEstrenaUnVertice.impar
    ((tramo ..).mpr ⟨p,b,v,g⟩) (Nat.succ_pos d)
  exact g.not_ge (h _ a.2 p b a.1 v)

theorem anterior (L : ℕ) :
    (∀x,0<x → x≤L → ¬Libre x) ↔ ∀n,0<n → n≤L → Fondo n → siguiente n≤L := by
  constructor
  · intro h n p l f
    exact ((CodexBAvocetasElSiguienteDeUnaClase.fijo f).mpr (h n p l)).le.trans l
  intro h x p l t
  obtain ⟨n,a,_⟩ := (CodexBAvocetasUnoPorClaseDeFuga.detecta p l).mp t
  obtain ⟨b,r,f,v⟩ := (caracter ..).mp a
  exact v.not_ge (h _ b r f)

end CodexBAvocetasLaUnionExactaDeLosIntervalos
#print axioms CodexBAvocetasLaUnionExactaDeLosIntervalos.hueco
#print axioms CodexBAvocetasLaUnionExactaDeLosIntervalos.solo_altos
#print axioms CodexBAvocetasLaUnionExactaDeLosIntervalos.anterior
