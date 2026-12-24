import CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana

/- Codex B · R1650 · Avocetas. En dos veces el largo más dos fechas mínimas habría dos visitas con la misma palabra. Si el valor cabe en los bits de la palabra, repetirían la visita. -/
namespace CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo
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
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)

theorem colision (g : Ventana (2*L+1) n m) :
    ∃i≤L+1,∃j≤L+1,i<j ∧ iterar (m+i) n≡iterar (m+j) n [MOD 2^L] := by
  let f (i : ℕ) := lugar L (iterar (m+i) n)
  have v (i : ℕ) (t : i≤L+1) : Ventana L n (m+i) := by
    intro k u
    rw [add_assoc]
    exact g _ (by omega)
  have w : ¬Set.InjOn f ↑(range (L+2)) := by
    intro a
    have b : image f (range (L+2))⊆range (L+1) := by
      intro q u
      obtain ⟨i,s,rfl⟩ := mem_image.mp u
      exact mem_range.mpr (Nat.lt_succ_of_le (chico (v i (Nat.le_of_lt_succ (mem_range.mp s)))))
    have y := card_le_card b
    rw [card_image_of_injOn a,card_range,card_range] at y
    omega
  unfold Set.InjOn at w
  push Not at w
  obtain ⟨i,p,j,q,e,h⟩ := w
  have t : i≤L+1 := Nat.le_of_lt_succ (mem_range.mp p)
  have s : j≤L+1 := Nat.le_of_lt_succ (mem_range.mp q)
  have y := iguales (v i t) (v j s) e
  rcases lt_or_gt_of_ne h with z|z
  · exact ⟨i,t,j,s,z,y⟩
  exact ⟨j,s,i,t,z,y.symm⟩

theorem corta (c : Cuadrado H) (l : L+1≤H) (p : 1<n) (v : Previa d n)
    (t : 3*n+d+1≤2^L) (u : m+2*L+1<d) (g : Ventana (2*L+1) n m) : False := by
  obtain ⟨i,r,j,s,y,e⟩ := colision g
  have b (a : ℕ) (q : a≤L+1) : iterar (m+a) n<2^L :=
    (altura v (by omega) (g a (by omega))).trans_le t
  exact distintas c p v (show m+i<m+j by omega) (by omega) (by omega)
    (e.eq_of_lt_of_lt (b i r) (b j s))

theorem falta (c : Cuadrado H) (l : L+1≤H) (p : 1<n) (v : Previa d n)
    (t : 3*n+d+1≤2^L) (u : m+2*L+1<d) :
    ∃i<2*L+2,minimo (m+i)<peso (m+i) n := by
  by_contra! z
  exact corta c l p v t u fun i a=>le_antisymm (z i (by omega)) (limite v (by omega))

end CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo
#print axioms CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.colision
#print axioms CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.corta
#print axioms CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.falta
