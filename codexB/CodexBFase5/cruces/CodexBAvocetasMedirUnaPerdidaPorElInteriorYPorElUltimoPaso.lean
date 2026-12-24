import CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones

/- Codex B · R1793 · Avocetas. En la franja de dos novenos la suma de los cobros no supera ocho. -/
namespace CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso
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

def franja (d y : ℕ) := En (d+1) (2/9) y
def falta (j y : ℕ) := fase j-inversa j y
def punta (j y : ℕ) :=
  if iterar j y%2=0 then 3*fase j+9*inversa j y else 3*falta j y

theorem precio (j y : ℕ) :
    punta j y=3*(falta j y+(3*inversa (j+1) y-2*inversa j y)) := by
  rcases Nat.mod_two_eq_zero_or_one (iterar j y) with p|p
  · rw [punta,ite_eq_left p,(CodexBAvocetasElCosteDeLasCuatroTerminaciones.par p).2,falta]
    ring
  rw [punta,ite_eq_right (by omega),(CodexBAvocetasElCosteDeLasCuatroTerminaciones.impar p).2]
  ring

theorem saldo (e y : ℕ) :
    36*(cima e-coste (e+1) y)=9*∑j ∈ range e,falta j y+punta e y := by
  obtain ⟨x,_,u⟩ := hay e
  have eq (j : ℕ) (l : j≤e) : CodexBAvocetasLaPerdidaExactaDeUnCambio.diferencia j x y=falta j y := by
    rw [CodexBAvocetasLaPerdidaExactaDeUnCambio.diferencia,falta,inversa,u.1 j l]
    rfl
  have a := desglose u y
  rw [sum_congr rfl (fun j l=>eq j (mem_range.mp l).le),eq e le_rfl] at a
  rw [cumbre u,precio]
  linarith only [a]

theorem admite (v : Previa (d+2) y) :
    franja d y ↔ 9*∑j ∈ range (d+1),falta j y+punta (d+1) y≤8 := by
  rw [←saldo,franja,En]
  constructor
  · rintro ⟨_,t⟩
    linarith only [t]
  exact fun t=>⟨v,by linarith only [t]⟩

end CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso
#print axioms CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso.precio
#print axioms CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso.saldo
#print axioms CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso.admite
