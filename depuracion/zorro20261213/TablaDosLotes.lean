import TablaDos
namespace RamaImpar
set_option maxHeartbeats 500000000
set_option maxRecDepth 24000

theorem entradasDos : (List.range 8).all (fun b => origenDos b 1 && origenDos b 2)=true := by
  decide +kernel

theorem filasDos : (List.range 9).all (fun k => filaDos (k+1) 0 && filaDos (k+1) 1)=true := by
  decide +kernel

theorem basesDos : (List.range 6).all (fun k => baseDos (k+1))=true := by
  decide +kernel

#print axioms entradasDos
#print axioms filasDos
#print axioms basesDos
end RamaImpar
