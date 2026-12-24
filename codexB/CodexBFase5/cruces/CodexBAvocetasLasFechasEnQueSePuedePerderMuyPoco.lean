import CodexBAvocetasElCosteDeLasCuatroTerminaciones

/- Codex B · R1630 · Avocetas. El último cambio del peso mínimo decide si cabe una segunda forma. En las fechas sin cambio el inverso anterior está estrictamente entre un tercio y un medio. -/
namespace CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco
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
open CodexBAvocetasElCosteDeLasCuatroTerminaciones (mismo par impar dos_pares par_impar impar_par dos_impares)

def Pausa (j : ℕ) := minimo (j+1)=minimo j

def Segunda (j n : ℕ) :=
  Pausa j ∧ Ras j n ∧ iterar j n%2=1 ∧ iterar (j+1) n%2=1

theorem distinta (j w : ℕ) : 2^(j+1)≠3^w := by
  intro e
  have h := CodexBAvocetasLaFirmaDelSufijo.impar w
  rw [←e,pow_succ,Nat.mul_mod_left] at h
  contradiction

theorem estricto (j : ℕ) : 3^minimo j<3*2^j := by
  by_cases v : j=0
  · subst j;decide +kernel
  refine lt_of_le_of_ne (abajo_min j) ?_
  intro e
  have h := CodexBAvocetasLaFirmaDelSufijo.impar (minimo j)
  rw [e,show j=j-1+1 by omega,pow_succ,←mul_assoc,Nat.mul_mod_left] at h
  contradiction

theorem intervalo (v : Ras j n) (t : Pausa j) :
    1<3*inversa j n ∧ 2*inversa j n<1 := by
  have p := piso (j+1)
  rw [t] at p
  have l := lt_of_le_of_ne p (distinta j _)
  rw [inversa,v j le_rfl,←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul,
      ←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  rw [pow_succ'] at l
  exact ⟨by exact_mod_cast estricto j,by exact_mod_cast l⟩

theorem bit (v : Ras (j+1) n) : iterar j n%2=0 ↔ Pausa j := by
  have h := partes j n
  rw [v (j+1) le_rfl,v j (by omega)] at h
  unfold Pausa
  omega

theorem ultimo (h : Extrema (j+1) a) : Ras j a :=
  fun i t=>h.1 i (by omega)

end CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco
#print axioms CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.distinta
#print axioms CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.estricto
#print axioms CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.intervalo
#print axioms CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.bit
#print axioms CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.ultimo
