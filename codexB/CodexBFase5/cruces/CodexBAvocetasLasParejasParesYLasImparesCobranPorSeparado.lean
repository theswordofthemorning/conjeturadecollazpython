import CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso

/- Codex B · R1748 · Avocetas. Dentro de cada bloque de dos veces L más dos aristas, las parejas de cada paridad cubren una ventana completa y cobran al menos una ficha. -/
namespace CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo limite Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (altura)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana)
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (gasto total)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas (dos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun (dos_cierres tras_resto)
open CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos (margen exige separa)
open CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo (ocho cinco extras dos_pasadas)
open CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso (alarga periodo)
open CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo (gira pesos recorta corta)
open CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno (pequena prohibida imposible)
open CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo (defecto falla)
open CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso (marca cargo paga cubre total_cargo)

theorem pareja (u : 1<y) (v : Previa (N+1) y) (p : 3*y+N+2≤2^L)
    (h : Ras N x) (q : m+(2*L+2)≤N) (l : r≤1) :
    ∃j<2*L+2,j%2=r ∧ 1≤cargo (m+j) x y := by
  obtain ⟨i,e,t⟩ := falla u v (by omega) (show m+r+2*L+1<N+1 by omega)
  have w : peso (m+r+i) x<peso (m+r+i) y := by rw [h _ (by omega)];exact t
  refine ⟨r+2*(i/2),by omega,by omega,cubre ?_⟩
  rcases (by omega : m+r+i=m+(r+2*(i/2)) ∨ m+r+i=m+(r+2*(i/2))+1) with f|f
  · exact Or.inl (by rwa [f] at w)
  exact Or.inr (by rwa [f] at w)

theorem tramo (u : 1<y) (v : Previa (N+1) y) (p : 3*y+N+2≤2^L)
    (h : Ras N x) (q : m+(2*L+2)≤N) :
    2≤∑i ∈ range (2*L+2),cargo (m+i) x y := by
  obtain ⟨i,l,r,t⟩ := pareja u v p h q (by decide : (0:ℕ)≤1)
  obtain ⟨j,s,b,g⟩ := pareja u v p h q (le_refl _)
  have z : ({i,j}:Finset ℕ)⊆range (2*L+2) := by
    intro a e
    simp only [mem_insert,mem_singleton] at e
    exact mem_range.mpr (by omega)
  have w := sum_le_sum_of_subset_of_nonneg (f:=fun j=>cargo (m+j) x y)
    z (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair (show i≠j by omega)] at w
  omega

theorem presupuesto (u : 1<y) (v : Previa (N+1) y) (p : 3*y+N+2≤2^L)
    (h : Ras N x) (q : k*(2*L+2)≤N) :
    2*k≤∑i ∈ range (k*(2*L+2)),cargo i x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k (2*L+2)] at q ⊢
    have t := ih (by omega)
    have w := tramo u v p h q
    rw [sum_range_add]
    omega

end CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado
#print axioms CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado.pareja
#print axioms CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado.tramo
#print axioms CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado.presupuesto
