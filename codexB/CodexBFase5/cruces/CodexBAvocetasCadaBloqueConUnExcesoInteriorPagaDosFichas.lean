import CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto

/- Codex B · R1737 · Avocetas. La posición excesiva y su vecina anterior pagan juntas al menos dos fichas. Cada bloque con una ventana completa las contiene. -/
namespace CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas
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

def pasos (L a : ℕ) := longitud L a+1

theorem dos (t : peso (i+1+1) x<peso (i+1+1) y) :
    2≤gasto i x y+gasto (i+1) x y := by
  have g := partes (i+1) y
  have u := Nat.mod_lt (iterar (i+1) y) (by decide : 0<2)
  unfold gasto avanza
  split_ifs <;> omega

theorem bloque (t : Salto (L+1) a r b s) (u : 0<y)
    (v : Previa (N+1) y) (p : 3*y+N+2≤2^L)
    (h : Ras N x) (q : m+pasos L a≤N) :
    2≤∑i ∈ range (pasos L a),gasto (m+i) x y := by
  unfold pasos at q ⊢
  obtain ⟨i,r,w⟩ := falta t u v (by omega) (show m+2+longitud L a≤N+1 by omega)
  have c : peso (m+i+1+1) x<peso (m+i+1+1) y := by
    rw [h _ (by omega),show m+i+1+1=m+2+i by omega]
    exact w
  have z : ({i,i+1}:Finset ℕ)⊆range (longitud L a+1) := by
    intro j e
    simp only [mem_insert,mem_singleton] at e
    exact mem_range.mpr (by omega)
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun j=>gasto (m+j) x y)
    z (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair (show i≠i+1 by omega),←add_assoc m i 1] at g
  exact (dos c).trans g

end CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas
#print axioms CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas.dos
#print axioms CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas.bloque
