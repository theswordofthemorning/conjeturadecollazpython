import Rastros
/- Test numérico. Al llegar a un entero menor que r se delega la cola
   en la inducción de FueraBordes. Se prueban los intervalos para el
   destino de la fecha cero y para el del paso 16. -/
namespace BordesPar
open Salidas

def evita (x : ℕ) : Bool :=
  decide (x < 65535) ||
  (decide (x < 387420485) &&
   !(decide (43046720≤x) && decide (x<43046721)) &&
   !(decide (129140161≤x) && decide (x<129140163)) &&
   !(decide (65535≤x) && decide (x<65536)) &&
   !(decide (196606≤x) && decide (x<196608)) &&
   !(decide (589820≤x) && decide (x<589824)) &&
   !(decide (1769464≤x) && decide (x<1769472)) &&
   !(decide (5308400≤x) && decide (x<5308416)) &&
   !(decide (15925216≤x) && decide (x<15925248)) &&
   !(decide (47775680≤x) && decide (x<47775744)) &&
   !(decide (143327104≤x) && decide (x<143327232)))

def mirar (r : ℕ) : ℕ → ℕ → Bool
  | 0,x => decide (x<r)
  | n+1,x => decide (x<r) || (evita x && mirar r n (T x))

def caso (r : ℕ) := decide (r<2 ∨ 65535≤r) || mirar r 135 r

def bloque : ℕ → ℕ → Bool
  | 0,r => caso r
  | n+1,r => bloque n r && bloque n (r+2^n)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem hoja0 : bloque 12 0 = true := by decide +kernel
theorem hoja1 : bloque 12 4096 = true := by decide +kernel
theorem hoja2 : bloque 12 8192 = true := by decide +kernel
theorem hoja3 : bloque 12 12288 = true := by decide +kernel
theorem hoja4 : bloque 12 16384 = true := by decide +kernel
theorem hoja5 : bloque 12 20480 = true := by decide +kernel
theorem hoja6 : bloque 12 24576 = true := by decide +kernel
theorem hoja7 : bloque 12 28672 = true := by decide +kernel
theorem hoja8 : bloque 12 32768 = true := by decide +kernel
theorem hoja9 : bloque 12 36864 = true := by decide +kernel
theorem hoja10 : bloque 12 40960 = true := by decide +kernel
theorem hoja11 : bloque 12 45056 = true := by decide +kernel
theorem hoja12 : bloque 12 49152 = true := by decide +kernel
theorem hoja13 : bloque 12 53248 = true := by decide +kernel
theorem hoja14 : bloque 12 57344 = true := by decide +kernel
theorem hoja15 : bloque 12 61440 = true := by decide +kernel

theorem tabla : bloque 16 0 = true := by
  rw [bloque,Bool.and_eq_true]
  constructor <;> rw [bloque,Bool.and_eq_true]
  all_goals constructor <;> rw [bloque,Bool.and_eq_true]
  all_goals constructor <;> rw [bloque,Bool.and_eq_true]
  all_goals constructor
  · exact hoja0
  · exact hoja1
  · exact hoja2
  · exact hoja3
  · exact hoja4
  · exact hoja5
  · exact hoja6
  · exact hoja7
  · exact hoja8
  · exact hoja9
  · exact hoja10
  · exact hoja11
  · exact hoja12
  · exact hoja13
  · exact hoja14
  · exact hoja15

#print axioms tabla
end BordesPar
