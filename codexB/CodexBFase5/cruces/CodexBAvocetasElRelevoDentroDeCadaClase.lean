import CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta

/- Codex B · R1453 · Avocetas. Al añadir un origen, un representante perpetuo se retira exactamente si el nuevo es su sucesor. El recién llegado ocupa entonces su lugar. -/
namespace CodexBAvocetasElRelevoDentroDeCadaClase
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
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter libre distinto)
open CodexBAvocetasUnoPorClaseDeFuga (visita_clase detecta)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)

theorem sale (a : n∈finales L) (b : n∉finales (L+1)) : siguiente n=L+1 := by
  obtain ⟨p,l,f,v⟩ := (caracter ..).mp (finalista.mp a)
  by_contra q
  exact b (finalista.mpr ((caracter ..).mpr ⟨p,by omega,f,by omega⟩))

theorem conserva (a : n∈finales (L+1)) (l : n≤L) : n∈finales L := by
  obtain ⟨p,_,f,v⟩ := (caracter ..).mp (finalista.mp a)
  exact finalista.mpr ((caracter ..).mpr ⟨p,l,f,by omega⟩)

theorem entra (L : ℕ) : L+1∈finales (L+1) ↔ Fondo (L+1) ∧ Libre (L+1) := by
  rw [finalista,caracter]
  exact ⟨fun ⟨_,_,f,v⟩=>⟨f,by
    by_contra u
    exact v.ne ((fijo f).mpr u).symm⟩,
    fun ⟨f,t⟩=>⟨Nat.succ_pos _,le_rfl,f,tras f t⟩⟩

theorem reemplaza (a : n∈finales L) (b : n∉finales (L+1)) :
    L+1∈finales (L+1) ∧ Identicos (L+1) n := by
  have g := sale a b
  have h := misma_clase (llega n)
  rw [g] at h
  exact ⟨(entra _).mpr ⟨g ▸ fondo n,by
    by_contra t
    exact otra t (identicos_symm h) (libre (finalista.mp a))⟩,h⟩

theorem pierde (a : n∈finales L) (b : L+1∈finales (L+1)) (h : Identicos (L+1) n) :
    n∉finales (L+1) := by
  intro t
  have q := distinto (finalista.mp b) (finalista.mp t) h
  have u := (finalista.mp a 0).2.1
  omega

end CodexBAvocetasElRelevoDentroDeCadaClase
#print axioms CodexBAvocetasElRelevoDentroDeCadaClase.sale
#print axioms CodexBAvocetasElRelevoDentroDeCadaClase.conserva
#print axioms CodexBAvocetasElRelevoDentroDeCadaClase.entra
#print axioms CodexBAvocetasElRelevoDentroDeCadaClase.reemplaza
#print axioms CodexBAvocetasElRelevoDentroDeCadaClase.pierde
