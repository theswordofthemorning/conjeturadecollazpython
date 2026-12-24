import CodexBAvocetasElBitSiguienteDeCadaRepresentante

/- Codex B · R1752 · Avocetas. El estado del origen real en el siguiente nivel se obtiene eligiendo el bit adecuado del resto actual. -/
namespace CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad ultimo)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay domina_coste)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (total gasto avanza)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (cargo)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (mirar correcto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras (paso_guia impar potencia nuevo sube cobro)
open CodexBAvocetasElBitSiguienteDeCadaRepresentante (Nodo estado rama bit)

theorem lleva (i y : ℕ) (e : y%2^(i+1)=y%2^i+2^i*b) :
    let z := iterar i (y%2^i)+3^peso i y*b
    T z=iterar (i+1) (y%2^(i+1)) ∧ impar z (3^peso i y)=3^peso (i+1) y := by
  have p (j : ℕ) : peso j (y%2^j)=peso j y := by
    have f := alzar j (y%2^j) (y/2^j)
    rw [Nat.mod_add_div] at f
    exact f.2.symm
  have r := (alzar i (y%2^i) b).1
  rw [←e,p i] at r
  have g : peso i (y%2^(i+1))=peso i y := by
    rw [e,(alzar ..).2,p i]
  refine ⟨by rw [ultimo,r],?_⟩
  have v := sube i (y%2^(i+1))
  rw [g,p (i+1),r] at v
  exact v

theorem avanza_nodo (h : Ras (i+1) x) (e : y%2^(i+1)=y%2^i+2^i*b) :
    rama (estado i x y) b=estado (i+1) x y := by
  obtain ⟨t,u⟩ := lleva i y e
  simp only [rama,estado,t,u,potencia h,cobro,cargo,←e,pow_succ' 2 i]

theorem inicial (x y : ℕ) : estado 0 x y=⟨1,1,0,0,1,0⟩ := by
  simp [estado,peso,iterar,total,Nat.mod_one]

end CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado
#print axioms CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado.lleva
#print axioms CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado.avanza_nodo
#print axioms CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado.inicial
