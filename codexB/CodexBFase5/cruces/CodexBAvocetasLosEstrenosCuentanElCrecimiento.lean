import CodexBAvocetasUnOrigenPorCadaVerticeNuevo

/- Codex B · R1445 · Avocetas. La diferencia de los mapas consecutivos es exactamente la imagen sin repeticiones de los orígenes que estrenan. -/
namespace CodexBAvocetasLosEstrenosCuentanElCrecimiento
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

open Classical in
noncomputable def activos (L d : ℕ) : Finset ℕ :=
  (Icc 1 L).filter (Nuevo L d)

theorem miembro : n∈activos L d ↔ Nuevo L d n := by
  classical
  rw [activos,mem_filter]
  exact ⟨And.right,fun a=>⟨mem_Icc.mpr ⟨a.1,a.2.1⟩,a⟩⟩

theorem reduce (l : j≤d) : activos L d⊆activos L j :=
  fun _ t=>miembro.mpr (prefijo (miembro.mp t) l)

theorem diferencia (L d : ℕ) :
    mapa L (d+1) \ mapa L d=(activos L d).image (iterar d) := by
  ext y
  constructor
  · intro h
    obtain ⟨x,⟨v,e⟩,_⟩ := CodexBAvocetasUnOrigenPorCadaVerticeNuevo.uno h
    exact mem_image.mpr ⟨x,miembro.mpr v,e⟩
  intro h
  obtain ⟨x,a,rfl⟩ := mem_image.mp h
  have v := miembro.mp a
  exact mem_sdiff.mpr ⟨esta v.1 v.2.1 (Nat.lt_succ_self _),fuera v⟩

theorem cantidad (L d : ℕ) :
    (mapa L (d+1)).card=(mapa L d).card+(activos L d).card := by
  have v : Set.InjOn (iterar d) ↑(activos L d) :=
    fun _ p _ q e=>unico (miembro.mp p) (miembro.mp q) e
  have a := card_sdiff_add_card_eq_card (crece (L:=L) (Nat.le_succ d))
  rw [diferencia,card_image_of_injOn v,add_comm] at a
  exact a.symm

end CodexBAvocetasLosEstrenosCuentanElCrecimiento
#print axioms CodexBAvocetasLosEstrenosCuentanElCrecimiento.miembro
#print axioms CodexBAvocetasLosEstrenosCuentanElCrecimiento.reduce
#print axioms CodexBAvocetasLosEstrenosCuentanElCrecimiento.diferencia
#print axioms CodexBAvocetasLosEstrenosCuentanElCrecimiento.cantidad
