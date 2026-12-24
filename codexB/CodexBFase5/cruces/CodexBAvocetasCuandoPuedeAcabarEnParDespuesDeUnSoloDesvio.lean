import CodexBAvocetasLasTerminacionesSinExcesosInteriores

/- Codex B · R1799 · Avocetas. El último paso par sólo cabe al tocar la última pareja y con fase a lo sumo dos quintos. -/
namespace CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio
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
open CodexBAvocetasLasTerminacionesSinExcesosInteriores (paso_final al_ras tres_finales)

theorem ultimo_corto (v : Previa (d+2) y) (c : Corto d t y) :
    peso (d+1) y=minimo (d+1) ∨ peso (d+1) y=minimo (d+1)+1 := by
  have b := partes d y
  have z := Nat.mod_lt (iterar d y) (by decide : 0<2)
  have a := limite v (by omega : d+1<d+2)
  rcases eq_or_ne d (t+1) with f|f
  · subst d
    have q := uno (no_juntas c.2.1)
    have e := c.2.2.1
    omega
  have q := siguiente d
  have e := c.2.2.2 d le_rfl f
  omega

theorem excepcional (c : Corto d t y)
    (p : peso (d+1) y=minimo (d+1)+1) :
    12*fase t+6*fase (d+1)≤8 ↔ d=t+1 ∧ fase t≤2/5 := by
  rcases eq_or_ne d (t+1) with f|f
  · subst d
    have w : fase (t+1+1)=4*fase t/3 := siempre c.2.1
    exact ⟨fun v=>⟨rfl,by linarith only [w,v]⟩,fun v=>by linarith only [w,v.2]⟩
  have a := c.2.2.2 d le_rfl f
  have e := paso_final a
  have u := Nat.mod_lt (iterar d y) (by decide : 0<2)
  have z := (siguiente d).1
  have g := doble (by unfold Pausa;omega : Pausa d)
  exact iff_of_false (by linarith only [g,(rango t).1,(rango d).1]) (fun h=>f h.1)

theorem breve (v : Previa (d+2) y) (c : Corto d t y) :
    franja d y ↔ iterar (d+1) y%2=1 ∨
      (d=t+1 ∧ peso (d+1) y=minimo (d+1)+1 ∧ fase t≤2/5) := by
  rw [admite v,un_paso c]
  have q := (pausa t).mp c.2.1
  rcases ultimo_corto v c with p|p
  · rw [igual p]
    rcases Nat.mod_two_eq_zero_or_one (iterar (d+1) y) with u|u
    · rw [ite_eq_left u]
      exact iff_of_false (by linarith only [(rango t).1,(rango (d+1)).1]) (by omega)
    rw [ite_eq_right (by omega)]
    exact iff_of_true (by linarith only [q]) (Or.inl u)
  rw [precio_dos p]
  rcases Nat.mod_two_eq_zero_or_one (iterar (d+1) y) with u|u
  · rw [ite_eq_left u,excepcional c p]
    simp only [u,p,zero_ne_one,false_or,true_and]
  rw [ite_eq_right (by omega)]
  exact iff_of_true (by linarith only [q,(rango (d+1)).2]) (Or.inl u)

end CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio
#print axioms CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio.ultimo_corto
#print axioms CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio.excepcional
#print axioms CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio.breve
