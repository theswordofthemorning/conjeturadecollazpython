import CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo

/- Codex B · R1649 · Avocetas. La suma de los déficits respecto a los pesos mínimos locales etiqueta la palabra de paridades. Dos ventanas con etiqueta igual tienen la misma palabra. -/
namespace CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja equivalen)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo finito amplia intervalo)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (precio)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior sin_ciclo distintas)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (tres altura ajusta)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana cero unidad orden margen)

def resta (x i : ℕ) := minimo (i+1)-peso (i+1) x
def lugar (L x : ℕ) := ∑i ∈ range L,resta x i

theorem chico (h : Ventana L n p) : lugar L (iterar p n)≤L := by
  have t (i : ℕ) (u : i∈range L) : resta (iterar p n) i≤1 := by
    have y := (margen h (show i+1≤L from mem_range.mp u)).2
    unfold resta
    omega
  simpa [lugar] using sum_le_sum t

theorem compara (u : Ventana L n p) (v : Ventana L n q)
    (l : inversa p n≤ inversa q n)
    (e : lugar L (iterar p n)=lugar L (iterar q n)) :
    ∀i≤L,peso i (iterar p n)=peso i (iterar q n) := by
  intro i t
  cases i with
  | zero => simp [peso]
  | succ i =>
    change i+1≤L at t
    have b := orden u v l t
    have z := (margen v t).1
    by_contra x
    refine (lt_irrefl (lugar L (iterar p n))) ?_
    conv => lhs; rw [e]
    apply sum_lt_sum
    · intro j y
      exact Nat.sub_le_sub_left (orden u v l (mem_range.mp y)) _
    refine ⟨i,mem_range.mpr t,?_⟩
    unfold resta
    omega

theorem iguales (u : Ventana L n p) (v : Ventana L n q)
    (e : lugar L (iterar p n)=lugar L (iterar q n)) :
    iterar p n≡iterar q n [MOD 2^L] := by
  rcases le_total (inversa p n) (inversa q n) with l|l
  · exact mismo_resto (compara u v l e)
  exact (mismo_resto (compara v u l e.symm)).symm

end CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana
#print axioms CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana.chico
#print axioms CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana.compara
#print axioms CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana.iguales
