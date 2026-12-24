import CodexBAvocetasQuienEstrenaUnVertice

/- Codex B · R1443 · Avocetas. El conjunto acumulado hasta el paso anterior coincide con el recinto y se puede describir por las fechas de visita. -/
namespace CodexBAvocetasElMapaAntesDelCorte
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

def mapa (L d : ℕ) : Finset ℕ :=
  ((Icc 1 L) ×ˢ (range d)).image (fun z=>iterar z.2 z.1)

theorem esta (p : 0<n) (b : n≤L) (l : j<d) : iterar j n∈mapa L d :=
  mem_image.mpr ⟨(n,j),mem_product.mpr ⟨mem_Icc.mpr ⟨p,b⟩,mem_range.mpr l⟩,rfl⟩

theorem dentro (h : y∈mapa L d) :
    ∃n,0<n ∧ n≤L ∧ ∃j<d,iterar j n=y := by
  obtain ⟨⟨n,j⟩,v,e⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_product.mp v
  obtain ⟨p,l⟩ := mem_Icc.mp a
  exact ⟨n,p,l,j,mem_range.mp b,e⟩

theorem crece (l : j≤d) : mapa L j⊆mapa L d := by
  intro y v
  obtain ⟨n,p,b,k,a,rfl⟩ := dentro v
  exact esta p b (a.trans_le l)

theorem coincide (q : 0<d) : mapa (fin M) d=recinto M d := by
  apply Subset.antisymm
  · intro y v
    obtain ⟨n,p,b,k,a,rfl⟩ := dentro v
    exact visita_corta p b a
  intro y v
  rcases mem_union.mp v with t|t
  · obtain ⟨p,l⟩ := mem_Icc.mp t
    have a := esta p (l.trans (cubre M)) q
    rwa [iterar] at a
  obtain ⟨⟨n,j⟩,g,rfl⟩ := mem_image.mp t
  obtain ⟨u,w⟩ := mem_product.mp g
  obtain ⟨p,b⟩ := mem_Icc.mp u
  exact esta (by omega : 0<n) b (mem_range.mp w)

end CodexBAvocetasElMapaAntesDelCorte
#print axioms CodexBAvocetasElMapaAntesDelCorte.esta
#print axioms CodexBAvocetasElMapaAntesDelCorte.dentro
#print axioms CodexBAvocetasElMapaAntesDelCorte.crece
#print axioms CodexBAvocetasElMapaAntesDelCorte.coincide
