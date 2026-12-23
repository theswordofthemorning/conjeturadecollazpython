import CodexBRestosDeEntrada

/- Codex B · Proyecciones ternarias de 4 T^16. Los conjuntos
   reducidos aceleran la comprobación finita. Se certifica cada
   proyección antes de usarla. -/
namespace CodexBTresCabeceras
open Salidas Reinicios CodexBRestosDeEntrada CodexBArranque
open QuinceMenos

def ambas : List ℕ := [230,275,311,473,572,635,761,788,815,959,977,1004,
  1085,1301,1328,1445,1472,1490,1688,1733,1769,1814,1976,2012,2138,2174]
def solo14 : List ℕ := [833,941,2291,2885,2939,3020,4478,5207,5936,7394,
  7502,8285,8474,9014,9446,9581,9824,10472,10553,10904,11039,11633,
  12011,13091,13820,13955,14549,16007,17033,17546,18194,18437,18572,19166,19544,19652]
def solo28 : List ℕ := [17546,28157,28616,39227,49838]

def control (r g : ℕ) :=
  (g%2187∈ambas → iterar 14 r%4=2) ∧ g%19683∉solo14 ∧
  (g%59049∈solo28 → g%59049=28616 ∧ (r%65536=5147 ∨ r%65536=28415 ∨ r%65536=31847))
instance (r g : ℕ) : Decidable (control r g) := by unfold control;infer_instance

set_option maxHeartbeats 350000000
set_option maxRecDepth 60000
set_option Elab.async false
theorem proy : (catorce++veintiocho).all (fun z=>decide ((3*z+2)%2187∈ambas))=true :=
  by decide +kernel
theorem proy14 : catorce.all (fun z=>decide ((9*z+14)%19683∈solo14))=true :=
  by decide +kernel
theorem proy28 : veintiocho.all (fun z=>decide ((9*z+14)%59049∈solo28))=true :=
  by decide +kernel

theorem comprueba : pendientes.all (fun r=>decide (control r (4*iterar 16 r)))=true :=
  by decide +kernel

end CodexBTresCabeceras
#print axioms CodexBTresCabeceras.proy
#print axioms CodexBTresCabeceras.proy14
#print axioms CodexBTresCabeceras.proy28
#print axioms CodexBTresCabeceras.comprueba
