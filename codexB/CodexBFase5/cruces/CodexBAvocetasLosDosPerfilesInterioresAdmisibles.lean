import CodexBAvocetasUnSoloTramoDeExcesoEnElInterior

/- Codex B · R1797 · Avocetas. Una o dos posiciones interiores suben una unidad y las demás se conservan. -/
namespace CodexBAvocetasLosDosPerfilesInterioresAdmisibles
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

def Corto (d t y : ℕ) :=
  t<d ∧ Pausa t ∧ peso (t+1) y=minimo (t+1)+1 ∧
    ∀j≤d,j≠t+1 → peso j y=minimo j

def Largo (d t y : ℕ) :=
  t+2≤d ∧ Pausa t ∧ peso (t+1) y=minimo (t+1)+1 ∧ peso (t+2) y=minimo (t+2)+1 ∧
    ∀j≤d,j≠t+1 → j≠t+2 → peso j y=minimo j

theorem forma (v : franja d y) : Ras d y ∨ (∃t,Corto d t y) ∨ ∃t,Largo d t y := by
  by_cases z : Ras d y
  · exact Or.inl z
  obtain ⟨t,l,a,p,q⟩ := empieza (show Previa (d+1) y from fun _ h=>v.1 _ (by omega)) z
  have r (j : ℕ) (u : j≤d) (g : j≠t+1) (s : j≠t+2) : peso j y=minimo j := by
    rcases le_or_gt j t with h|h
    · exact a j h
    exact siguientes v (by omega : minimo (t+1)<peso (t+1) y) (by omega) u
  by_cases b : t+2≤d ∧ minimo (t+2)<peso (t+2) y
  · have x := partes (t+1) y
    have e := Nat.mod_lt (iterar (t+1) y) (by decide : 0<2)
    have k := uno (no_juntas p)
    change peso (t+2) y=_ at x
    change minimo (t+2)=_ at k
    exact Or.inr (Or.inr ⟨t,b.1,p,q,by omega,r⟩)
  refine Or.inr (Or.inl ⟨t,l,p,q,?_⟩)
  intro j u g
  rcases eq_or_ne j (t+2) with rfl|e
  · have f := limite v.1 (by omega : t+2<d+2)
    omega
  exact r _ u g e

theorem un_paso (c : Corto d t y) :
    9*∑j ∈ range (d+1),falta j y=12*fase t := by
  have l := c.1
  rw [sum_eq_single_of_mem (t+1) (mem_range.mpr (by omega)),precio_uno c.2.2.1,doble c.2.1]
  · ring
  exact fun j h q=>cero (c.2.2.2 _ (by have b := mem_range.mp h;omega) q)

theorem dos_pasos (c : Largo d t y) :
    9*∑j ∈ range (d+1),falta j y=20*fase t := by
  have l := c.1
  have g : ({t+1,t+2}:Finset ℕ)⊆range (d+1) := by
    intro j p
    simp only [mem_insert,mem_singleton] at p
    exact mem_range.mpr (by omega)
  have u : ∑j ∈ ({t+1,t+2}:Finset ℕ),falta j y=∑j ∈ range (d+1),falta j y := by
    apply sum_subset g
    intro j h v
    have b := mem_range.mp h
    simp only [mem_insert,mem_singleton] at v
    exact cero (c.2.2.2.2 j (by omega) (by omega) (by omega))
  rw [←u,sum_pair (by omega),precio_uno c.2.2.1,precio_uno c.2.2.2.1,
    doble c.2.1,siempre c.2.1]
  ring

end CodexBAvocetasLosDosPerfilesInterioresAdmisibles
#print axioms CodexBAvocetasLosDosPerfilesInterioresAdmisibles.forma
#print axioms CodexBAvocetasLosDosPerfilesInterioresAdmisibles.un_paso
#print axioms CodexBAvocetasLosDosPerfilesInterioresAdmisibles.dos_pasos
