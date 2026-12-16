/- Cuenta finita de los tipos y pares que pasan las desigualdades de escala. -/
import VentanaY
namespace ContarArcosY
open VentanaY

def peso (i : Nat) := 2^(6-i/2-i%2)

def tipos := (List.range 12).filter fun i =>
  decide (piso (i%2)*num (i/2) < 54*den (i/2) (i%2))

def pasa (i j : Nat) : Bool :=
  @decide (Compatible (i/2) (i%2) (j/2) (j%2)) (by unfold Compatible; infer_instance)

def pares := (List.range 12).flatMap fun i =>
  ((List.range 12).filter (pasa i)).map fun j => (i,j)

theorem cantidad : tipos = List.range 11 ∧ (tipos.map peso).sum=188 ∧
    ((List.range 12).map peso).sum=189 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cuenta : pares.length=71 ∧ (pares.map fun (i,j) => peso i*peso j).sum=20476 := by
  decide

end ContarArcosY
#print axioms ContarArcosY.cantidad
#print axioms ContarArcosY.cuenta
