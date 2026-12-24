import CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso

/- Codex B · R1736 · Avocetas. El retorno de la guía y una colisión de restos limitan la duración del peso mínimo sin necesitar acuerdo previo de los dos relojes. -/
namespace CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto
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

def longitud (L a : ℕ) := L+1+a

theorem impide (t : Salto (L+1) a r b s) (u : 0<y)
    (v : Previa h y) (q : m+longitud L a≤h)
    (w : Ventana (longitud L a-1) y m) (e : i+k≤L+1) (g : 0<k) :
    iterar (m+i) y≠iterar (m+i+k) y := by
  intro f
  obtain ⟨j,l,o,c⟩ := encuentra t (m+i)
  have a₁ := t.corta
  unfold longitud at q w
  have p₁ : peso j y=minimo j := by
    have v₁ := w (j-m) (by omega)
    rwa [Nat.add_sub_of_le (by omega : m≤j)] at v₁
  exact sin_vuelta v u p₁ c g (by omega) (by omega) (periodo f l)

theorem no_cabe (t : Salto (L+1) a r b s) (u : 0<y)
    (v : Previa h y) (p : 3*y+h+1≤2^L)
    (q : m+longitud L a≤h) (w : Ventana (longitud L a-1) y m) : False := by
  have a₁ := t.corta
  have g : Ventana (2*L+1) y m :=
    fun i l=>w i (by unfold longitud;omega)
  obtain ⟨i,l,j,z,o,e⟩ := colision g
  have c (k : ℕ) (r : k≤L+1) : iterar (m+k) y<2^L :=
    (altura v (by unfold longitud at q;omega) (g k (by omega))).trans_le p
  have f := e.eq_of_lt_of_lt (c i l) (c j z)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le o.le
  rw [←add_assoc] at f
  exact impide t u v q w z (by omega) f

theorem falta (t : Salto (L+1) a r b s) (u : 0<y)
    (v : Previa h y) (p : 3*y+h+1≤2^L) (q : m+longitud L a≤h) :
    ∃i<longitud L a,minimo (m+i)<peso (m+i) y := by
  by_contra! e
  have f := t.corta
  exact no_cabe t u v p q fun i l=>le_antisymm (e i (by unfold longitud at *;omega))
    (limite v (by unfold longitud at *;omega))

end CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto
#print axioms CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto.impide
#print axioms CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto.no_cabe
#print axioms CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto.falta
