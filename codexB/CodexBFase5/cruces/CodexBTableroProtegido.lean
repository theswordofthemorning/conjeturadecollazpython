import CodexBCincoNiveles

/- Codex B · Las 25 combinaciones de los niveles de salida
   y entrada entre los 6800 padres. -/
namespace CodexBTableroProtegido
open CodexBCincoNiveles (bloqueo entrada)
open QuinceMenos (pendientes)
set_option maxRecDepth 58000
set_option maxHeartbeats 120000000
set_option Elab.async false

def tabla (i j : ℕ) := match i,j with
  | 0,0 => 178
  | 0,1 => 178
  | 0,2 => 176
  | 0,3 => 140
  | 0,4 => 4098
  | 1,0 => 12
  | 1,1 => 12
  | 1,2 => 12
  | 1,3 => 9
  | 1,4 => 235
  | 2,0 => 17
  | 2,1 => 17
  | 2,2 => 17
  | 2,3 => 13
  | 2,4 => 326
  | 3,0 => 31
  | 3,1 => 31
  | 3,2 => 31
  | 3,3 => 24
  | 3,4 => 628
  | 4,0 => 26
  | 4,1 => 26
  | 4,2 => 26
  | 4,3 => 20
  | 4,4 => 517
  | _,_ => 0

def parte (i j : ℕ) := pendientes.filter fun r=>decide (bloqueo r = i ∧ entrada r=j)

private theorem c00 : (parte 0 0).length=178 := by decide +kernel
private theorem c01 : (parte 0 1).length=178 := by decide +kernel
private theorem c02 : (parte 0 2).length=176 := by decide +kernel
private theorem c03 : (parte 0 3).length=140 := by decide +kernel
private theorem c04 : (parte 0 4).length=4098 := by decide +kernel
private theorem c10 : (parte 1 0).length=12 := by decide +kernel
private theorem c11 : (parte 1 1).length=12 := by decide +kernel
private theorem c12 : (parte 1 2).length=12 := by decide +kernel
private theorem c13 : (parte 1 3).length=9 := by decide +kernel
private theorem c14 : (parte 1 4).length=235 := by decide +kernel
private theorem c20 : (parte 2 0).length=17 := by decide +kernel
private theorem c21 : (parte 2 1).length=17 := by decide +kernel
private theorem c22 : (parte 2 2).length=17 := by decide +kernel
private theorem c23 : (parte 2 3).length=13 := by decide +kernel
private theorem c24 : (parte 2 4).length=326 := by decide +kernel
private theorem c30 : (parte 3 0).length=31 := by decide +kernel
private theorem c31 : (parte 3 1).length=31 := by decide +kernel
private theorem c32 : (parte 3 2).length=31 := by decide +kernel
private theorem c33 : (parte 3 3).length=24 := by decide +kernel
private theorem c34 : (parte 3 4).length=628 := by decide +kernel
private theorem c40 : (parte 4 0).length=26 := by decide +kernel
private theorem c41 : (parte 4 1).length=26 := by decide +kernel
private theorem c42 : (parte 4 2).length=26 := by decide +kernel
private theorem c43 : (parte 4 3).length=20 := by decide +kernel
private theorem c44 : (parte 4 4).length=517 := by decide +kernel

theorem cuenta {i j : ℕ} (a : i≤4) (b : j≤4) : (parte i j).length=tabla i j := by
  interval_cases i <;> interval_cases j
  · exact c00
  · exact c01
  · exact c02
  · exact c03
  · exact c04
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44

theorem positivas {i j : ℕ} (a : i≤4) (b : j≤4) : 0<tabla i j := by
  interval_cases i <;> interval_cases j <;> decide +kernel

end CodexBTableroProtegido
#print axioms CodexBTableroProtegido.cuenta
#print axioms CodexBTableroProtegido.positivas
