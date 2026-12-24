import CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador

/- Codex B · R1740 · Avocetas. En profundidades binarias arbitrariamente grandes D, con 2D+8 sitios por cambio ya no queda ninguna clase próxima con origen positivo hasta dos elevado a D. -/
namespace CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos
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
open CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial (muchos precio evita)
open CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador (cofinal ajustado)

theorem cupo (l : 8*k+4≤L) (p : y≤2^(L-2)) :
    3*y+k*(2*L+4)+2≤2^L := by
  have f := CodexBAvocetasLaCifraQueDecide.cuadrado L (by omega)
  have g : 4*(k*(2*L+4)+2)≤L*L := by
    have u := Nat.mul_le_mul_right L l
    nlinarith only [u,l]
  have q : 2^L=2^(L-2)*4 := by
    rw [show 4=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  omega

theorem por_pisos (N k : ℕ) (g : 0<k) :
    ∃D≥N,∀y d x : ℕ,0<y → y≤2^D → Previa (d+2) y → Extrema (d+1) x →
      k*(2*D+8)≤d → (k:ℚ)<9*(coste (d+2) x-coste (d+2) y) := by
  obtain ⟨L,l,t⟩ := ajustado (N+8*k+6)
  refine ⟨L-2,by omega,fun y d x u p v h z=>t k y d x u g v h ?_ (cupo (by omega) p)⟩
  rwa [show 2*L+4=2*(L-2)+8 by omega]

theorem salida (Y k : ℕ) (g : 0<k) :
    ∃N,∀d≥N,∀y x : ℕ,0<y → y≤Y → Previa (d+2) y → Extrema (d+1) x →
      (k:ℚ)<9*(coste (d+2) x-coste (d+2) y) := by
  obtain ⟨D,l,t⟩ := por_pisos Y k g
  exact ⟨k*(2*D+8),fun d z y x u p v h=>t y d x u
    (p.trans (l.trans (show D<2^D from Nat.lt_two_pow_self).le)) v h z⟩

end CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos
#print axioms CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.cupo
#print axioms CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.por_pisos
#print axioms CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.salida
