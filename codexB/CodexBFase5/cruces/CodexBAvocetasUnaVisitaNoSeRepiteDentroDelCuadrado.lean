import CodexBAvocetasTresPesosCuentanTodaLaFranja

/- Codex B · R1646 · Avocetas. El acuerdo de los dos relojes excluye los ciclos por encima de uno de longitud cubierta. Antes del primer cruce las visitas de cualquier tramo de esa longitud son distintas. -/
namespace CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado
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

theorem inferior (v : Previa d n) (u : i<d) : n≤ iterar i n := by
  have e := identidad i n
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^i)
  exact (Nat.mul_le_mul_right n (v i u)).trans ((Nat.le_add_right _ _).trans_eq e.symm)

theorem sin_ciclo (c : Cuadrado H) (p : 0<k) (l : k≤H)
    (e : iterar k x=x) (t : ∀i<k,1< iterar i x) : False := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have q : 1<x := by simpa [iterar] using t 0 p
    have g : Cruza k x := ⟨k,le_rfl,vuelta (by omega) e p⟩
    obtain ⟨j,r,s⟩ := (equivalen (c x q) l).mpr g
    refine ih (iterar j x) s ?_ ?_
    · rw [←sumar,add_comm,sumar,e]
    intro i b
    rw [←sumar]
    rcases lt_or_ge (j+i) k with u|u
    · exact t _ u
    obtain ⟨f,z⟩ := Nat.exists_eq_add_of_le u
    rw [z,sumar,e]
    exact t f (by omega)

theorem distintas (c : Cuadrado H) (p : 1<n) (v : Previa d n)
    (u : i<j) (g : j≤d) (l : j≤ i+H) (e : iterar i n=iterar j n) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u.le
  rw [sumar] at e
  refine sin_ciclo c (by omega : 0<k) (by omega) e.symm ?_
  intro q f
  rw [←sumar]
  exact p.trans_le (inferior v (by omega))

end CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado
#print axioms CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado.inferior
#print axioms CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado.sin_ciclo
#print axioms CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado.distintas
