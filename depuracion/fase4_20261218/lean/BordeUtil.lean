import Rastros

/- Exclusión de los intervalos que sirven de destino bajo 524287.
   Se conserva expresamente la posibilidad del vecino derecho más alto. -/
namespace BordeUtil
open Salidas

def evita (x : ℕ) : Bool :=
  decide (x < 344373767) ||
  (decide (344373767<x) && decide (x<27894275192) &&
   !(decide (1033121302≤x) && decide (x<1033121303)) &&
   !(decide (3099363908≤x) && decide (x<3099363912)) &&
   !(decide (9298091728≤x) && decide (x<9298091736)))

def mirar (r : ℕ) : ℕ → ℕ → Bool
  | 0,x => decide (x<r)
  | n+1,x => decide (x<r) || (evita x && mirar r n (T x))

def caso (r : ℕ) := decide (r<2 ∨ 524287≤r) || mirar r 173 r

def bloque : ℕ → ℕ → Bool
  | 0,r => caso r
  | n+1,r => bloque n r && bloque n (r+2^n)

set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

theorem hoja0 : bloque 14 0 = true := by decide +kernel
theorem hoja1 : bloque 14 16384 = true := by decide +kernel
theorem hoja2 : bloque 14 32768 = true := by decide +kernel
theorem hoja3 : bloque 14 49152 = true := by decide +kernel
theorem hoja4 : bloque 14 65536 = true := by decide +kernel
theorem hoja5 : bloque 14 81920 = true := by decide +kernel
theorem hoja6 : bloque 14 98304 = true := by decide +kernel
theorem hoja7 : bloque 14 114688 = true := by decide +kernel
theorem hoja8 : bloque 14 131072 = true := by decide +kernel
theorem hoja9 : bloque 14 147456 = true := by decide +kernel
theorem hoja10 : bloque 14 163840 = true := by decide +kernel
theorem hoja11 : bloque 14 180224 = true := by decide +kernel
theorem hoja12 : bloque 14 196608 = true := by decide +kernel
theorem hoja13 : bloque 14 212992 = true := by decide +kernel
theorem hoja14 : bloque 14 229376 = true := by decide +kernel
theorem hoja15 : bloque 14 245760 = true := by decide +kernel
theorem hoja16 : bloque 14 262144 = true := by decide +kernel
theorem hoja17 : bloque 14 278528 = true := by decide +kernel
theorem hoja18 : bloque 14 294912 = true := by decide +kernel
theorem hoja19 : bloque 14 311296 = true := by decide +kernel
theorem hoja20 : bloque 14 327680 = true := by decide +kernel
theorem hoja21 : bloque 14 344064 = true := by decide +kernel
theorem hoja22 : bloque 14 360448 = true := by decide +kernel
theorem hoja23 : bloque 14 376832 = true := by decide +kernel
theorem hoja24 : bloque 14 393216 = true := by decide +kernel
theorem hoja25 : bloque 14 409600 = true := by decide +kernel
theorem hoja26 : bloque 14 425984 = true := by decide +kernel
theorem hoja27 : bloque 14 442368 = true := by decide +kernel
theorem hoja28 : bloque 14 458752 = true := by decide +kernel
theorem hoja29 : bloque 14 475136 = true := by decide +kernel
theorem hoja30 : bloque 14 491520 = true := by decide +kernel
theorem hoja31 : bloque 14 507904 = true := by decide +kernel

theorem tabla : bloque 19 0 = true := by
  rw [bloque,Bool.and_eq_true]
  constructor <;> rw [bloque,Bool.and_eq_true]
  all_goals constructor <;> rw [bloque,Bool.and_eq_true]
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
  · exact hoja16
  · exact hoja17
  · exact hoja18
  · exact hoja19
  · exact hoja20
  · exact hoja21
  · exact hoja22
  · exact hoja23
  · exact hoja24
  · exact hoja25
  · exact hoja26
  · exact hoja27
  · exact hoja28
  · exact hoja29
  · exact hoja30
  · exact hoja31

#print axioms tabla
end BordeUtil
