import CodexBAvocetasDosHijosDeDistintoPeso

/- Codex B · R851 · Avocetas. En j pasos se compensa cada impar con cuatro unidades de estado. Al terminar, un margen constante permite ajustar el peso residual y alcanzar la progresión de partida. -/
namespace CodexBAvocetasUnaExponencialConElPesoFijado
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo paquetes
variable {s v h j w t k y : ℕ}

open CodexBAvocetasLosTresLevantamientosDeCadaResto (alturas cero maximo inicio multiplo)
open CodexBAvocetasCuatroPorImpar (ceros positivo)
open CodexBAvocetasDosRamasPorOchoPasos (par)

open CodexBAvocetasDosHijosDeDistintoPeso (cuota avanza suma)

theorem nace (p : 5≤v) (l : 4*v+58≤h) (e : s+4*v=4*w+16) (o : s<64) (y : ℕ) :
    valor s y≤4095*cuenta h w y := by
  by_cases u : y%3=0
  · rw [multiplo u];omega
  obtain ⟨i,_,t⟩ := positivo u (show 0<w by omega) (j:=h+1) (by omega)
  have a : 0<cuenta h w y := card_pos.mpr ⟨i,(primero ..).mpr t⟩
  have b := maximo s y
  omega

theorem pondera (p : 5≤v) (l : 4*v+58≤h) (e : s+j+4*v=4*w+16) (y : ℕ) :
    33^j*valor s y≤25^j*4095*cuenta (h+j) w y := by
  induction j generalizing s w y with
  | zero =>
    by_cases o : 64≤s
    · simp [cero o]
    simpa using nace p l e (by omega) y
  | succ j ih =>
    by_cases o : 64≤s
    · simp [cero o]
    have b := (alturas y).2 s (by omega)
    apply suma b (avanza (show 0<w by omega) s (h+j) y)
    · exact ih (by omega) (2*y)
    unfold izquierda cuota
    split
    · exact ih (by omega) _
    simp

theorem fijo (p : 5≤v) (l : 4*v+58≤h) (u : y%3≠0) (t : ℕ) :
    33^(4*t) ≤ 25^(4*t)*3*cuenta (h+4*t) (v+t) y := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<4095 by decide)
  have g := pondera p l (show 16+4*t+4*v=4*(v+t)+16 by omega) y
  calc
    _ ≤ 3*valor 16 y*33^(4*t) := Nat.mul_le_mul_right _ (inicio u)
    _ = 3*(33^(4*t)*valor 16 y) := by ring
    _ ≤ 3*(25^(4*t)*4095*cuenta (h+4*t) (v+t) y) := Nat.mul_le_mul_left 3 g
    _ = _ := by ring

end CodexBAvocetasUnaExponencialConElPesoFijado
#print axioms CodexBAvocetasUnaExponencialConElPesoFijado.nace
#print axioms CodexBAvocetasUnaExponencialConElPesoFijado.pondera
#print axioms CodexBAvocetasUnaExponencialConElPesoFijado.fijo
