import CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes

/- Codex B · R1796 · Avocetas. El segundo desvío interior, si existe, sigue inmediatamente al primero. -/
namespace CodexBAvocetasUnSoloTramoDeExcesoEnElInterior
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno separadas no_juntas)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (empieza desglose)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (avanza gasto total)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (hasta)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En cima cumbre Admisible)
open CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate (primera dos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja falta punta precio saldo admite)
open CodexBAvocetasLosTresPreciosDelUltimoPaso (cero igual estaciona precio_uno precio_dos grande)
open CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes (pausa doble paso siempre estrecha tercero)

theorem cabe (v : franja d y) (a : Extrema (d+1) x) : total d x y≤3 := by
  by_contra! h
  have b := v.2
  rw [cumbre a] at b
  change coste (d+2) x-coste (d+2) y≤2/9 at b
  have z := pierde a v.1 h
  norm_num at z
  linarith only [b,z]

theorem otra (u : peso (j+1) x<peso (j+1) y) :
    1≤gasto j x y ∧ (peso j y≤peso j x → gasto j x y=2) := by
  have z := partes j y
  have q := Nat.mod_lt (iterar j y) (by decide : 0<2)
  rw [gasto,ite_eq_left u]
  unfold avanza
  split <;> omega

theorem lejos (u : peso p x<peso p y) (e : p+2≤j)
    (t : peso j x<peso j y) : 4≤total j x y := by
  obtain _|k := j
  · omega
  have q := dos u
  have w := otra t
  rw [primera]
  rcases lt_or_ge (peso k x) (peso k y) with a|a
  · obtain _|m := k
    · omega
    have c := (otra a).1
    have v := hasta (by omega : p≤m) x y
    rw [primera]
    omega
  have g := w.2 a
  have v := hasta (by omega : p≤k) x y
  omega

theorem siguientes (v : franja d y) (l : minimo p<peso p y) (e : p+2≤j) (s : j≤d) :
    peso j y=minimo j := by
  obtain ⟨x,_,a⟩ := hay (d+1)
  refine le_antisymm ?_ (limite v.1 (by omega))
  by_contra! z
  have f := lejos (show peso p x<peso p y by rwa [a.1 _ (by omega)]) e
    (show peso j x<peso j y by rwa [a.1 _ (by omega)])
  have b := cabe v a
  have w := hasta s x y
  omega

end CodexBAvocetasUnSoloTramoDeExcesoEnElInterior
#print axioms CodexBAvocetasUnSoloTramoDeExcesoEnElInterior.cabe
#print axioms CodexBAvocetasUnSoloTramoDeExcesoEnElInterior.otra
#print axioms CodexBAvocetasUnSoloTramoDeExcesoEnElInterior.lejos
#print axioms CodexBAvocetasUnSoloTramoDeExcesoEnElInterior.siguientes
