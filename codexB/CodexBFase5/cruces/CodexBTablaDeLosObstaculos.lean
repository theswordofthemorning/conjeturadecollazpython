import CodexBCincoNiveles

/- Codex B · 51 padres dan todos los testigos de la obstrucción
   en el paso del peso 11 a la columna 6. -/
namespace CodexBTablaDeLosObstaculos
open Salidas (T iterar)
open Reinicios (peso)
open CodexBCincoNiveles (nivel once huella)
open QuinceMenos (pendientes)
set_option maxRecDepth 56000
set_option maxHeartbeats 170000000
set_option Elab.async false

def testigos : List ℕ := [30367,37359,41455,74223,78319,94951,101095,
  102895,111087,113383,128091,136863,139759,150247,
  161439,172527,176623,187111,193255,193627,202399,
  209391,248551,285415,297703,299503,324699,336367,
  340711,358047,369135,373231,389863,399007,405999,
  423583,430575,434671,445159,467439,471535,482023,
  488167,504303,506599,521307,530079,537319,543463,
  580327,
  586843]
def columnas : List ℕ := [27,31,39,47,63,71,91,103,111,123,127]
def fila (g c : ℕ) := huella g+59049*((c+128-huella g%128)*25%128)
def visita (z j r : ℕ) := decide
    (2+peso 16 r≤10+peso j z ∧ iterar j z%3^(2+peso 16 r)=iterar 16 r)
def paso (g c : ℕ) := decide ((c+1)%2^(nivel g+2)=0) ||
    testigos.any (visita (fila g c) (nivel g+3))
def revisa (g : ℕ) := !(once g) || columnas.all (paso g)

theorem todos : pendientes.all (fun r=>decide (r%128∈columnas))=true := by decide +kernel
theorem lista : testigos.all (fun r=>decide (r∈pendientes))=true := by decide +kernel
theorem numero : testigos.length=51 := by decide +kernel
theorem comprueba : (List.range 81).all revisa=true := by decide +kernel

end CodexBTablaDeLosObstaculos
#print axioms CodexBTablaDeLosObstaculos.todos
#print axioms CodexBTablaDeLosObstaculos.lista
#print axioms CodexBTablaDeLosObstaculos.comprueba
