import CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas

/- Codex B · R1629 · Avocetas. Dos pasos al final de un mismo prefijo mínimo bastan para comparar los cuatro costes posibles en unidades del inverso de ese prefijo. -/
namespace CodexBAvocetasElCosteDeLasCuatroTerminaciones
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min un_tercio resta total)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (balance precio lejos)
open CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas (hasta separacion)

theorem mismo (a₁ : Ras d a) (b₁ : Ras d b) : inversa d a=inversa d b ∧ coste d a=coste d b := by
  have e (j : ℕ) (t : j≤d) : inversa j a=inversa j b := by
    rw [inversa,inversa,a₁ j t,b₁ j t]
  have g := suma d a
  rw [e d le_rfl,sum_congr rfl (fun j h=>e j (mem_range.mp h).le)] at g
  exact ⟨e d le_rfl,by linarith only [g,suma d b]⟩

theorem par (h : iterar j n%2=0) :
    coste (j+1) n=coste j n ∧ inversa (j+1) n=2*inversa j n := by
  rw [coste,coste,inversa,inversa,extra,h,ite_eq_left rfl,partes,h,add_zero,pow_succ]
  exact ⟨rfl,by ring⟩

theorem impar (h : iterar j n%2=1) :
    coste (j+1) n=coste j n+inversa j n/3 ∧ inversa (j+1) n=2*inversa j n/3 := by
  have v := CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.paso j n
  have g := final_impar h
  constructor <;> linarith only [v,g]

theorem dos_pares (a : iterar j n%2=0) (b : iterar (j+1) n%2=0) :
    coste (j+2) n=coste j n := by rw [(par b).1,(par a).1]

theorem par_impar (a : iterar j n%2=0) (b : iterar (j+1) n%2=1) :
    coste (j+2) n=coste j n+2*inversa j n/3 := by
  rw [(impar b).1,(par a).1,(par a).2]

theorem impar_par (a : iterar j n%2=1) (b : iterar (j+1) n%2=0) :
    coste (j+2) n=coste j n+inversa j n/3 := by rw [(par b).1,(impar a).1]

theorem dos_impares (a : iterar j n%2=1) (b : iterar (j+1) n%2=1) :
    coste (j+2) n=coste j n+5*inversa j n/9 := by
  rw [(impar b).1,(impar a).1,(impar a).2]
  ring

end CodexBAvocetasElCosteDeLasCuatroTerminaciones
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.mismo
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.par
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.impar
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.dos_pares
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.par_impar
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.impar_par
#print axioms CodexBAvocetasElCosteDeLasCuatroTerminaciones.dos_impares
