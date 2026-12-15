import AnclasVariables
namespace RamaImpar
set_option maxHeartbeats 600000000
set_option maxRecDepth 15000

private theorem ancla1 : listaAncla 1=true := by decide +kernel
private theorem ancla2 : listaAncla 2=true := by decide +kernel
private theorem ancla3 : listaAncla 3=true := by decide +kernel
private theorem ancla4 : listaAncla 4=true := by decide +kernel
private theorem ancla5 : listaAncla 5=true := by decide +kernel
private theorem ancla6 : listaAncla 6=true := by decide +kernel

theorem anclasListas {k : Nat} (a : 1≤k) (b : k≤6) : listaAncla k=true := by
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ancla1
  · exact ancla2
  · exact ancla3
  · exact ancla4
  · exact ancla5
  · exact ancla6

#print axioms anclasListas
end RamaImpar
