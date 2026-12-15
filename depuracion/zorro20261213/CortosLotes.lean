/- Verificación por el núcleo de los cruces de los primeros bloques. -/
import CasosCortos
namespace RamaImpar
set_option maxHeartbeats 500000000
set_option maxRecDepth 18000

private theorem cubre10 : loteCorto 1 0=true := by decide +kernel
private theorem cubre11 : loteCorto 1 1=true := by decide +kernel
private theorem cubre12 : loteCorto 1 2=true := by decide +kernel
private theorem cubre13 : loteCorto 1 3=true := by decide +kernel
private theorem cubre20 : loteCorto 2 0=true := by decide +kernel
private theorem cubre21 : loteCorto 2 1=true := by decide +kernel
private theorem cubre22 : loteCorto 2 2=true := by decide +kernel
private theorem cubre23 : loteCorto 2 3=true := by decide +kernel
private theorem cubre30 : loteCorto 3 0=true := by decide +kernel
private theorem cubre31 : loteCorto 3 1=true := by decide +kernel
private theorem cubre32 : loteCorto 3 2=true := by decide +kernel
private theorem cubre33 : loteCorto 3 3=true := by decide +kernel
private theorem cubre40 : loteCorto 4 0=true := by decide +kernel
private theorem cubre41 : loteCorto 4 1=true := by decide +kernel
private theorem cubre42 : loteCorto 4 2=true := by decide +kernel
private theorem cubre43 : loteCorto 4 3=true := by decide +kernel
private theorem cubre50 : loteCorto 5 0=true := by decide +kernel
private theorem cubre51 : loteCorto 5 1=true := by decide +kernel
private theorem cubre52 : loteCorto 5 2=true := by decide +kernel
private theorem cubre53 : loteCorto 5 3=true := by decide +kernel

theorem cortosListos {s E : Nat} (h : 1≤s) (l : s≤5) (e : E<4) : loteCorto s E=true := by
  have a : s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  have b : E=0 ∨ E=1 ∨ E=2 ∨ E=3 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl
  · exact cubre10
  · exact cubre11
  · exact cubre12
  · exact cubre13
  · exact cubre20
  · exact cubre21
  · exact cubre22
  · exact cubre23
  · exact cubre30
  · exact cubre31
  · exact cubre32
  · exact cubre33
  · exact cubre40
  · exact cubre41
  · exact cubre42
  · exact cubre43
  · exact cubre50
  · exact cubre51
  · exact cubre52
  · exact cubre53

#print axioms cortosListos
end RamaImpar
