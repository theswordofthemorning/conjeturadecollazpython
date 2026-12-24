import CodexBAvocetasElUltimoFondoEnElIntervalo

/- Codex B · R1449 · Avocetas. Cada clase sin repetición presente en el intervalo aporta exactamente un origen que estrena en todos los cortes. -/
namespace CodexBAvocetasUnoPorClaseDeFuga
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

theorem visita_clase (p : 0<n) (l : n≤L) (v : Libre n) :
    ∃!x, Siempre L x ∧ Identicos x n := by
  classical
  let s := (Icc 1 L).filter fun x=>Fondo x ∧ Identicos x n
  have mem (x) : x∈s ↔ (0<x ∧ x≤L) ∧ Fondo x ∧ Identicos x n := by
    simp only [s,mem_filter,mem_Icc,Nat.lt_iff_add_one_le]
  have u := visita_min n
  have ne : s.Nonempty := ⟨minimo n,(mem _).mpr
    ⟨⟨positiva_x p u,(acota (CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.refl n)).trans l⟩,
      CodexBAvocetasElMinimoEnteroDeLasLlegadas.gana _,misma_clase u⟩⟩
  let y := s.max' ne
  obtain ⟨⟨a,b⟩,f,t⟩ := (mem _).mp (max'_mem s ne)
  have w : Libre y := by
    by_contra r
    exact otra r (identicos_symm t) v
  have z : L<siguiente y := by
    by_contra! c
    have q := identicos_trans (misma_clase (llega y)) t
    exact (tras f w).not_ge (le_max' s _
      ((mem _).mpr ⟨⟨positiva_x a (llega y),c⟩,fondo y,q⟩))
  have e := (caracter ..).mpr ⟨a,b,f,z⟩
  exact ⟨y,⟨e,t⟩,fun x h=>distinto h.1 e (identicos_trans h.2 (identicos_symm t))⟩

theorem detecta (p : 0<n) (l : n≤L) :
    Libre n ↔ ∃x,Siempre L x ∧ Identicos x n := by
  refine ⟨fun v=>(visita_clase p l v).exists,?_⟩
  rintro ⟨x,a,e⟩
  by_contra t
  exact otra t e (libre a)

end CodexBAvocetasUnoPorClaseDeFuga
#print axioms CodexBAvocetasUnoPorClaseDeFuga.visita_clase
#print axioms CodexBAvocetasUnoPorClaseDeFuga.detecta
