import CodexBAvocetasLosDosPerfilesInterioresAdmisibles

/- Codex B · R1798 · Avocetas. Si el peso anterior es el mínimo se permiten diez y once, junto a cero uno en las pausas. -/
namespace CodexBAvocetasLasTerminacionesSinExcesosInteriores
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
open CodexBAvocetasUnSoloTramoDeExcesoEnElInterior (cabe otra lejos siguientes)
open CodexBAvocetasLosDosPerfilesInterioresAdmisibles (Corto Largo forma un_paso dos_pasos)

theorem paso_final (p : peso d y=minimo d) :
    peso (d+1) y=minimo d+iterar d y%2 := by rw [partes,p]

theorem al_ras (v : Previa (d+2) y) (h : Ras d y) :
    franja d y ↔ punta (d+1) y≤8 := by
  rw [admite v,sum_eq_zero (fun j t=>cero (h j (by have q := mem_range.mp t;omega)))]
  simp

theorem tres_finales (v : Previa (d+2) y) (h : Ras d y) :
    franja d y ↔ iterar d y%2=1 ∨ iterar (d+1) y%2=1 := by
  have e := paso_final (h d le_rfl)
  have a := limite v (by omega : d+1<d+2)
  have p := Nat.mod_two_eq_zero_or_one (iterar d y)
  have r := (rango (d+1)).2
  rw [al_ras v h]
  by_cases b : Pausa d
  · have z := doble b
    unfold Pausa at b
    rcases p with g|g
    · rw [igual (by omega : peso (d+1) y=minimo (d+1))]
      rcases Nat.mod_two_eq_zero_or_one (iterar (d+1) y) with t|t
      · rw [ite_eq_left t]
        constructor
        · intro f
          linarith only [z,f,(rango d).1]
        omega
      rw [ite_eq_right (by omega)]
      exact iff_of_true (by norm_num) (Or.inr t)
    rw [precio_dos (by omega : peso (d+1) y=minimo (d+1)+1)]
    exact iff_of_true (by split <;> linarith only [r]) (Or.inl g)
  have u := uno b
  rw [igual (by omega : peso (d+1) y=minimo (d+1))]
  exact iff_of_true (by split <;> linarith only [paso b,(rango d).2]) (Or.inl (by omega))

end CodexBAvocetasLasTerminacionesSinExcesosInteriores
#print axioms CodexBAvocetasLasTerminacionesSinExcesosInteriores.paso_final
#print axioms CodexBAvocetasLasTerminacionesSinExcesosInteriores.al_ras
#print axioms CodexBAvocetasLasTerminacionesSinExcesosInteriores.tres_finales
