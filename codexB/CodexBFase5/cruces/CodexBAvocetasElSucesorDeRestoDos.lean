import CodexBAvocetasLosGanadoresDeLaSalida

/- Codex B · R1463 · Avocetas. Para una base de fondo que se fuga, el sucesor es el paso de T exactamente cuando tiene resto dos módulo tres. -/
namespace CodexBAvocetasElSucesorDeRestoDos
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

theorem impar (v : Fondo n) (p : 0<n) : n%2=1 := by
  have a := v 1 0 (by decide) (T n) (by rw [iterar,iterar,iterar])
  rw [T] at a
  split at a <;> omega

theorem forzado (p : 0<n) (h : Fondo n) (v : Libre n) :
    siguiente n%3=2 ↔ siguiente n=T n := by
  have a := CodexBAvocetasElSiguienteDeUnaClase.tras h v
  have b : siguiente n≤T n := acota (CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.refl _)
  have q := impar h p
  constructor
  · intro r
    have t : Sale n (siguiente n) :=
      ⟨a,b.trans (CodexBAvocetasElRecintoDeUnaFranja.bajo le_rfl),r⟩
    obtain ⟨x,u,l,w,e⟩ := CodexBAvocetasBastaElPrimerPasoQueSale.sale t
    have f : Fondo (T x) := by rw [e];exact CodexBAvocetasElSiguienteDeUnaClase.fondo n
    have c := sigue u w l (by rwa [e]) f
    have g : Siempre n n := (caracter ..).mpr ⟨p,le_rfl,h,a⟩
    have id : IgualdadIdentitaria.Identicos x n := by
      have j := CodexBAvocetasLaFilaDeUnRecord.visita x 1
      rw [iterar,iterar,e] at j
      exact IgualdadIdentitaria.identicos_trans j (misma_clase (CodexBAvocetasElSiguienteDeUnaClase.llega n))
    have i := CodexBAvocetasElUltimoFondoEnElIntervalo.distinto c g id
    rw [i] at e
    exact e.symm
  intro e
  rw [e,T]
  split <;> omega

theorem exacto (p : 0<n) (h : Fondo n) (v : Libre n) :
    siguiente n%3=2 ↔ Fondo (T n) :=
  (forzado p h v).trans (CodexBAvocetasElMinimoEnteroDeLasLlegadas.propio (T n)).symm

end CodexBAvocetasElSucesorDeRestoDos
#print axioms CodexBAvocetasElSucesorDeRestoDos.impar
#print axioms CodexBAvocetasElSucesorDeRestoDos.forzado
#print axioms CodexBAvocetasElSucesorDeRestoDos.exacto
