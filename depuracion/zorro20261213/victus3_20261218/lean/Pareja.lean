import RedBase
import Reinicios

/-! La pareja que aparece en el corte 2^20 de G59. Los plazos desde
el parámetro completo incluyen los 16 pasos para llegar a X. -/
namespace Pareja
open IdentidadBase Salidas Reinicios

def socio (v : Nat) := 4323945631 + 2*3^58*v
def enlace (v : Nat) := 5113986463 + 3^23*v

theorem desde_a (v : Nat) :
    peso 74 (X (8670+2^74*v)) = 46 ∧
    iterar 74 (X (8670+2^74*v)) = 6485918447 + 3^59*v := by
  have i : X (8670+2^74*v) = X 8670 + 2^74*(1594323*v) := by
    unfold X
    omega
  have w : peso 74 (X 8670) = 46 := by decide +kernel
  have y : iterar 74 (X 8670) = 6485918447 := by decide +kernel
  rw [i,(alzar 74 _ _).1,(alzar 74 _ _).2,w,y]
  exact ⟨rfl,by omega⟩

theorem rama_a (v : Nat) :
    0 < socio v ∧ socio v < n (8670+2^74*v) ∧
    iterar 90 (n (8670+2^74*v)) = T (socio v) := by
  refine ⟨by unfold socio; omega, by unfold socio n; omega, ?_⟩
  rw [show 90=16+74 by rfl, sumar, entrada, (desde_a v).2]
  symm
  apply Salidas.paso
  right
  unfold socio
  omega

theorem desde_b (v : Nat) :
    iterar 24 (X (911361+2^24*v)) = enlace v := by
  have i : X (911361+2^24*v) = X 911361 + 2^24*(1594323*v) := by
    unfold X
    omega
  have w : peso 24 (X 911361) = 10 := by decide +kernel
  have y : iterar 24 (X 911361) = 5113986463 := by decide +kernel
  rw [i,(alzar 24 _ _).1,w,y]
  unfold enlace
  omega

theorem rama_b (v : Nat) :
    0 < enlace v ∧ enlace v < n (911361+2^24*v) ∧
    iterar 40 (n (911361+2^24*v)) = enlace v := by
  refine ⟨by unfold enlace; omega, by unfold enlace n; omega, ?_⟩
  rw [show 40=16+24 by rfl,sumar,entrada,desde_b]

theorem arista (v : Nat) :
    iterar 40 (X (911361+2^40*v)) = X (8670+3^21*v) := by
  have eq : 911361+2^40*v=911361+2^24*(2^16*v) := by omega
  have e : enlace (2^16*v) = n (8670+3^21*v) := by unfold enlace n; omega
  rw [show 40=24+16 by rfl,eq,sumar,desde_b,e,entrada]

theorem en_red (v : Nat) :
    RedBase.Arista 59 (911361+2^40*v) (8670+3^21*v) :=
  ⟨40,0,by decide,by decide,arista v⟩

#print axioms desde_a
#print axioms rama_a
#print axioms rama_b
#print axioms arista
#print axioms en_red
end Pareja
