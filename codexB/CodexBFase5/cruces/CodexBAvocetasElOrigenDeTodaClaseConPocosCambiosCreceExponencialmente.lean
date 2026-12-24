import CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado

/- Codex B · R1749 · Avocetas. Sin suponer acuerdo en ningún cuadrado, todos los orígenes positivos mayores que uno pagan más de k novenos al superar el umbral de longitud para su tamaño. -/
namespace CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente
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
open CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado (pareja tramo presupuesto)

open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)

theorem perdida (u : 1<y) (g : 0<k)
    (v : Previa (d+2) y) (h : Extrema (d+1) x)
    (z : k*(2*L+2)≤d) (p : 3*y+k*(2*L+2)+2≤2^L) :
    (k:ℚ)<9*(coste (d+2) x-coste (d+2) y) := by
  have l : Previa (k*(2*L+2)+1) y := fun i e=>v i (by omega)
  have e : Ras (k*(2*L+2)) x := fun i t=>h.1 i (by omega)
  have w : 2*k≤∑i ∈ range d,cargo i x y := (presupuesto u l p e le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono z) fun _ _ _=>Nat.zero_le _)
  have c : 2*k≤total d x y := w.trans ((Nat.le_add_right ..).trans_eq (total_cargo ..))
  have r := desigual h v (by omega)
  have f : (2:ℚ)*k≤total d x y := by exact_mod_cast c
  linarith only [r,f]

theorem borde (u : 1<y) (g : 0<k)
    (v : Previa (d+2) y) (h : Extrema (d+1) x)
    (l : 9*(coste (d+2) x-coste (d+2) y)≤(k:ℚ))
    (z : k*(2*L+2)≤d) : 2^L<3*y+k*(2*L+2)+2 :=
  lt_of_not_ge fun t=>l.not_gt (perdida u g v h z t)

theorem todos (u : 1<y) (g : 0<k)
    (v : Previa (d+2) y) (h : Extrema (d+1) x)
    (l : 9*(coste (d+2) x-coste (d+2) y)≤(k:ℚ))
    (p : 8*k+2≤D) (z : k*(2*D+6)≤d) : 2^D<y := by
  have q : k*(2*(D+2)+2)≤d := by rwa [show 2*(D+2)+2=2*D+6 by omega]
  have w := borde u g v h l q
  by_contra! e
  have a := CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.cupo
    (by omega : 8*k+4≤D+2) (show y≤2^(D+2-2) from e)
  have r := Nat.mul_le_mul_left k (show 2*(D+2)+2≤2*(D+2)+4 by omega)
  omega

end CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente
#print axioms CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.perdida
#print axioms CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.borde
#print axioms CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.todos
