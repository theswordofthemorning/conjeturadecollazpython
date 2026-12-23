import CodexBInversasRectas

/- Codex B · Subfamilia del padre 27 a 43 bits y 15 tritos.
   El control inverso parte de la fecha 58, no del máximo. -/
namespace CodexBBarrera27
open Salidas CodexBRectas CodexBInversasRectas

def r (x b k : ℕ) : Recta := ⟨x,2^b*3^k⟩
def inicio := r 27 59 17
def cumbre := r 4616 14 50
def sitio := r 46 1 54
def salida := r 23 0 54
def techo := escala 171 inicio

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem cubierto : protege techo inicio 91 sitio=true := by decide +kernel

end CodexBBarrera27

#print axioms CodexBBarrera27.cubierto
