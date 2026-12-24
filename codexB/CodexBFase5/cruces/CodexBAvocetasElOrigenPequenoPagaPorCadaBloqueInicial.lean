import CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas

/- Codex B · R1738 · Avocetas. Un origen positivo suficientemente pequeño pierde estrictamente más de un noveno por cada bloque completo del tramo inicial, incluso si el largo total es mayor. -/
namespace CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (altura)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (gasto total avanza)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso (alarga periodo sin_vuelta)
open CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto (longitud impide no_cabe falta)
open CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas (pasos dos bloque)

theorem muchos (t : Salto (L+1) a r b s) (u : 0<y)
    (v : Previa (N+1) y) (p : 3*y+N+2≤2^L)
    (h : Ras N x) (z : k*pasos L a≤N) : 2*k≤total (k*pasos L a) x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k (pasos L a)] at z ⊢
    have c := ih (by omega)
    have w := bloque t u v p h z
    rw [total,sum_range_add]
    unfold total at c
    omega

theorem precio (t : Salto (L+1) a r b s) (u : 0<y) (g : 0<k)
    (v : Previa (d+2) y) (h : Extrema (d+1) x)
    (z : k*pasos L a≤d) (p : 3*y+k*pasos L a+2≤2^L) :
    (k:ℚ)<9*(coste (d+2) x-coste (d+2) y) := by
  have l : Previa (k*pasos L a+1) y := fun i e=>v i (by omega)
  have a₁ : Ras (k*pasos L a) x := fun i e=>h.1 i (by omega)
  have e : 2*k≤total d x y := (muchos t u l p a₁ le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono z) fun _ _ _=>Nat.zero_le _)
  have c := desigual h v (by omega)
  have f : (2:ℚ)*k≤total d x y := by exact_mod_cast e
  linarith only [c,f]

theorem evita (t : Salto (L+1) a r b s) (u : 0<y) (g : 0<k)
    (v : Previa (d+2) y) (h : Extrema (d+1) x)
    (l : 9*(coste (d+2) x-coste (d+2) y)≤(k:ℚ)) (z : k*pasos L a≤d) :
    2^L<3*y+k*pasos L a+2 :=
  lt_of_not_ge fun p=>l.not_gt (precio t u g v h z p)

end CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial
#print axioms CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial.muchos
#print axioms CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial.precio
#print axioms CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial.evita
