import CodexBTestigosDeDieciocho

/- Codex B · Comprobación separada de los dieciocho árboles. -/
namespace CodexBDieciochoCasos
open CodexBTestigosDeDieciocho (comprueba primera)
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false

private theorem c1 : comprueba 1=true := by decide +kernel
private theorem c2 : comprueba 2=true := by decide +kernel
private theorem c3 : comprueba 3=true := by decide +kernel
private theorem c4 : comprueba 4=true := by decide +kernel
private theorem c5 : comprueba 5=true := by decide +kernel
private theorem c6 : comprueba 6=true := by decide +kernel
private theorem c7 : comprueba 7=true := by decide +kernel
private theorem c8 : comprueba 8=true := by decide +kernel
private theorem c9 : comprueba 9=true := by decide +kernel
private theorem c10 : comprueba 10=true := by decide +kernel
private theorem c11 : comprueba 11=true := by decide +kernel
private theorem c12 : comprueba 12=true := by decide +kernel
private theorem c13 : comprueba 13=true := by decide +kernel
private theorem c14 : comprueba 14=true := by decide +kernel
private theorem c15 : comprueba 15=true := by decide +kernel
private theorem c16 : comprueba 16=true := by decide +kernel
private theorem c17 : comprueba 17=true := by decide +kernel

theorem todas {i : ℕ} (l : i<18) : comprueba i=true := by
  match i with
  | 0 => exact primera
  | 1 => exact c1
  | 2 => exact c2
  | 3 => exact c3
  | 4 => exact c4
  | 5 => exact c5
  | 6 => exact c6
  | 7 => exact c7
  | 8 => exact c8
  | 9 => exact c9
  | 10 => exact c10
  | 11 => exact c11
  | 12 => exact c12
  | 13 => exact c13
  | 14 => exact c14
  | 15 => exact c15
  | 16 => exact c16
  | 17 => exact c17
  | n+18 => omega

end CodexBDieciochoCasos
#print axioms CodexBDieciochoCasos.todas
