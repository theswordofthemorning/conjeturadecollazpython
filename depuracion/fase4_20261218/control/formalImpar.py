"""Verificar la tabla 300 de Codex B con el criterio local de PesoVecino."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar
from saldoImpar import tabla


def certificar(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip())
    for f in [*BASE[:3], FASE/'lean'/'PesoVecino.lean']:
        print(compilar(f,destino,entorno), flush=True)
    filas = tabla(op.tabla,op.anterior)
    lean = destino/'TablaImpar.lean'
    datos = ',\n'.join('  ⟨'+','.join(map(str,f))+'⟩' for f in filas)
    lean.write_text(f'''import PesoVecino
open PesoVecino Salidas
namespace TablaImpar
def datos : Tabla := #[
{datos}]
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem verificada : correcta datos=true := by decide +kernel
theorem familia {{x u n : Nat}} (a : 1<x) (f : x+1=2^16*u)
    (l : leer datos n 2 (iterar 16 x)=1) (q : Nat) :
    let y:=x+2^(16+n)*q
    0<y-1 ∧ y-1<y ∧ iterar (16+n) y=iterar (16+n) (y-1) :=
  eleva (k:=15) verificada a f l q
#print axioms verificada
#print axioms familia
end TablaImpar
''',encoding='utf-8')
    informe = compilar(lean,destino,entorno)
    assert "'TablaImpar.verificada' does not depend on any axioms" in informe
    print(informe)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('destino','tabla','anterior'):
        p.add_argument('--'+c,type=Path,required=True)
    certificar(p.parse_args())
