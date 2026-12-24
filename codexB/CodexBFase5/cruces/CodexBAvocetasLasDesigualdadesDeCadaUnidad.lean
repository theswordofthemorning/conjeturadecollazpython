import CodexBAvocetasLosPesosDelBordeExterior

/- Codex B · R912 · Avocetas. Los tres levantamientos permiten tratar la división entre tres en el hijo impar. Las constantes se aplican a todo entero positivo. -/
namespace CodexBAvocetasLasDesigualdadesDeCadaUnidad
open Finset
open Salidas (iterar T)
open CodexBAvocetasLosPesosDelBordeExterior (paquetes digito masa hijo impar Valida todas coeficientes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso paquetes
variable {x y z n X D w a b : ℕ}

theorem valida (y : ℕ) : Valida y := by
  have h := todas (y%19683/243) (by omega) (y%19683%243) (by omega)
  rw [Nat.div_add_mod] at h
  have a : masa (y%19683)=masa y := by
    unfold masa
    rw [show y%19683%6561=y%6561 by omega]
  have b : masa (2*(y%19683))=masa (2*y) := by
    unfold masa
    rw [show 2*(y%19683)%6561=2*y%6561 by omega]
  have c : impar (y%19683)=impar y := by
    unfold impar
    rw [show y%19683%3=y%3 by omega]
    split
    · unfold masa hijo
      rw [show ((2*(y%19683)-1)/3)%6561=((2*y-1)/3)%6561 by omega]
    rfl
  simpa only [Valida,a,b,c,show y%19683%3=y%3 by omega] using h

theorem maximo (x : ℕ) : masa x≤4095 := by unfold masa digito;omega

theorem regresa (a : x%3=2) : 0<hijo x ∧ (hijo x)%2=1 ∧ T (hijo x)=x := by
  unfold hijo
  rw [T,ite_eq_right (by omega)]
  omega

theorem doble (x : ℕ) : 57434^5*(2*x)^4≤100000^5*x^4 := by
  rw [mul_pow,←mul_assoc]
  exact Nat.mul_le_mul_right _ coeficientes.1

theorem impar_cota (x : ℕ) : 138316^5*(hijo x)^4≤100000^5*x^4 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3^4)
  have l : 3*hijo x≤2*x := by unfold hijo;omega
  calc
    _ = 138316^5*(3*hijo x)^4 := by ring
    _ ≤ 138316^5*(2*x)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = 138316^5*2^4*x^4 := by ring
    _ ≤ 100000^5*3^4*x^4 := Nat.mul_le_mul_right _ coeficientes.2
    _ = _ := by ring

end CodexBAvocetasLasDesigualdadesDeCadaUnidad
#print axioms CodexBAvocetasLasDesigualdadesDeCadaUnidad.valida
#print axioms CodexBAvocetasLasDesigualdadesDeCadaUnidad.maximo
#print axioms CodexBAvocetasLasDesigualdadesDeCadaUnidad.regresa
#print axioms CodexBAvocetasLasDesigualdadesDeCadaUnidad.doble
#print axioms CodexBAvocetasLasDesigualdadesDeCadaUnidad.impar_cota
