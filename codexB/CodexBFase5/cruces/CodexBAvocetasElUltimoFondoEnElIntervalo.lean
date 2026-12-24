import CodexBAvocetasLasDosPruebasConCualquierCierre

/- Codex B · R1448 · Avocetas. Un origen estrena para siempre exactamente si es de fondo y el siguiente de su clase rebasa el intervalo. -/
namespace CodexBAvocetasElUltimoFondoEnElIntervalo
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo visita)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans Collatz)
open CodexBIdentidad (shortcut)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasCuandoUnaLlegadaSeAdelanta (temprano)
open CodexBAvocetasUnOrigenPermanentePorCuencaCiclica (otra)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente llega fondo tras exacto fijo)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasElRecintoDeUnaFranja (recinto zona bajo visita_corta)
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite)
open CodexBAvocetasElPasoAnteriorALaVuelta (Hasta)
open CodexBAvocetasElTestDeUnaVueltaComun (bases una)
open CodexBAvocetasElCardinalYaBasta (cerrado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio sale impar alto)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece coincide)
open CodexBAvocetasUnOrigenPorCadaVerticeNuevo (fuera existe)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)

def Siempre (L n : ℕ) := ∀d,Nuevo L d n

theorem caracter (L n : ℕ) :
    Siempre L n ↔ 0<n ∧ n≤L ∧ Fondo n ∧ L<siguiente n := by
  constructor
  · intro v
    have p := (v 0).1
    refine ⟨p,(v 0).2.1,fun d=>(v d).2.2.1,?_⟩
    have a : Alcanza (T n) (siguiente n) := visita_min _
    have b := positiva_x p (llega n)
    obtain ⟨d,k,l,e⟩ := (temprano ..).mp a
    exact lt_of_not_ge (fun h=>(v d).2.2.2 _ b h k l e)
  rintro ⟨p,l,f,t⟩ d
  refine ⟨p,l,f d,?_⟩
  intro x _ h k u e
  exact t.not_ge ((acota ((temprano ..).mpr ⟨d,k,u,e⟩)).trans h)

theorem libre (a : Siempre L n) : Libre n := by
  obtain ⟨_,l,f,v⟩ := (caracter ..).mp a
  by_contra t
  exact v.not_ge (((fijo f).mpr t).le.trans l)

theorem distinto (a : Siempre L n) (t : Siempre L x) (e : Identicos n x) :
    n=x := by
  obtain ⟨_,l,f,v⟩ := (caracter ..).mp a
  obtain ⟨_,h,g,w⟩ := (caracter ..).mp t
  rcases lt_trichotomy n x with b|b|b
  · exact False.elim (v.not_ge ((exacto b g e).trans h))
  · exact b
  exact False.elim (w.not_ge ((exacto b f (identicos_symm e)).trans l))

end CodexBAvocetasElUltimoFondoEnElIntervalo
#print axioms CodexBAvocetasElUltimoFondoEnElIntervalo.caracter
#print axioms CodexBAvocetasElUltimoFondoEnElIntervalo.libre
#print axioms CodexBAvocetasElUltimoFondoEnElIntervalo.distinto
