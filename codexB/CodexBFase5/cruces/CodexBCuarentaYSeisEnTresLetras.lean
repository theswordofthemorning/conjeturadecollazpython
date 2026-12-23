import CodexBLectorDeTresPosiciones

/- Codex B · R239. Exhaustividad de la búsqueda de triples.
   Un inicio es admisible si la tercera letra conserva al
   menos una continuación con saldo no negativo. -/
namespace CodexBCuarentaYSeisEnTresLetras
open CodexBLectorDeTresPosiciones (prueba)
set_option maxHeartbeats 220000000
set_option maxRecDepth 30000

theorem descarta : prueba 2 47=false := by decide +kernel
theorem un_paso_menos : prueba 2 46=true := by decide +kernel

end CodexBCuarentaYSeisEnTresLetras
#print axioms CodexBCuarentaYSeisEnTresLetras.descarta
#print axioms CodexBCuarentaYSeisEnTresLetras.un_paso_menos

