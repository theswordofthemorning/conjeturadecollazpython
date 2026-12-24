import CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio

/- Codex B · R1800 · Avocetas. Justo entre tres octavos y dos quintos se puede retrasar una posición la recuperación. -/
namespace CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio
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
open CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio (ultimo_corto excepcional breve)

theorem sale (c : Largo d t y) (u : franja d y) : 3/8<fase t := by
  by_contra! l
  have g := (estrecha c.2.1).mpr l
  have q := tercero c.2.1 g
  have a := (admite u.1).mp u
  rw [dos_pasos c] at a
  have e := c.2.2.2.1
  have p := partes (t+2) y
  change peso (t+3) y=_ at p
  change minimo (t+3)=minimo (t+2) at g
  rcases lt_or_eq_of_le c.1 with b|b
  · have v := c.2.2.2.2 (t+3) (by omega) (by omega) (by omega)
    omega
  rw [show d+1=t+3 by omega] at a
  have z := grande (by omega : minimo (t+3)<peso (t+3) y)
  linarith only [z,q,a,(rango t).1]

theorem ancho (v : Previa (d+2) y) (c : Largo d t y) :
    franja d y ↔ 3/8<fase t ∧ fase t≤2/5 ∧
      peso (d+1) y=minimo (d+1) ∧ iterar (d+1) y%2=1 := by
  constructor
  · intro u
    have p := sale c u
    have a := (admite v).mp u
    rw [dos_pasos c] at a
    have e : peso (d+1) y=minimo (d+1) := by
      rcases lt_or_eq_of_le (limite v (by omega : d+1<d+2)) with l|l
      · linarith only [grande l,(rango (d+1)).1,p,a]
      exact l.symm
    rw [igual e] at a
    split at a
    · linarith only [p,a,(rango (d+1)).1]
    exact ⟨p,by linarith only [a],e,by omega⟩
  rintro ⟨_,t,e,p⟩
  rw [admite v,dos_pasos c,igual e,ite_eq_right (by omega)]
  linarith only [t]

theorem respuesta (v : Previa (d+2) y) :
    franja d y ↔
    (Ras d y ∧ (iterar d y%2=1 ∨ iterar (d+1) y%2=1)) ∨
    (∃t,Corto d t y ∧ (iterar (d+1) y%2=1 ∨
      (d=t+1 ∧ peso (d+1) y=minimo (d+1)+1 ∧ fase t≤2/5))) ∨
    (∃t,Largo d t y ∧ 3/8<fase t ∧ fase t≤2/5 ∧
      peso (d+1) y=minimo (d+1) ∧ iterar (d+1) y%2=1) := by
  constructor
  · intro a
    rcases forma a with h|⟨t,c⟩|⟨t,c⟩
    · exact Or.inl ⟨h,(tres_finales v h).mp a⟩
    · exact Or.inr (Or.inl ⟨t,c,(breve v c).mp a⟩)
    exact Or.inr (Or.inr ⟨t,c,(ancho v c).mp a⟩)
  rintro (⟨h,p⟩|⟨t,c,p⟩|⟨t,c,p⟩)
  · exact (tres_finales v h).mpr p
  · exact (breve v c).mpr p
  exact (ancho v c).mpr p

end CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio
#print axioms CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio.sale
#print axioms CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio.ancho
#print axioms CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio.respuesta
