"""Continuar desde TodasHormigas y verificar también las parejas reducidas."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import FASE, compilar, ejecutar
from contrastarPuente import leer


def formal(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    base = op.hormigas.resolve()
    assert (base/'TodasHormigas.olean').is_file()
    entorno = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0-rc2',
                   LEAN_PATH=os.pathsep.join([str(destino), str(base)]))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    for nombre in ['PuenteEscala', 'DosProgresiones', 'VueltaVecina', 'AvisoPrevio']:
        print(compilar(FASE/'lean'/(nombre+'.lean'), destino, entorno), flush=True)
    filas = []
    for e in leer(op.tabla):
        j = e['fecha_origen']
        filas.append((j, j-1, e['origen'], e['visitante'], 1, 1))
    assert len(filas) == 49
    for i in range(0, len(filas), 7):
        nombre = f'VerPuentes{i//7:02}'
        datos = ',\n'.join('  '+str(f) for f in filas[i:i+7])
        p = destino/(nombre+'.lean')
        p.write_text(f'''import AvisoPrevio
namespace {nombre}
open Salidas AvisoPrevio
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
def lista : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
{datos}]
theorem datos : lista.all vale=true := by decide +kernel
theorem menores {{j d x y : Nat}} (e : (j,d,x,y,1,1) ∈ lista) :
    ∀ q, 0 < y+2^d*q ∧ y+2^d*q < x+2^j*q ∧
      iterar j (x+2^j*q) = iterar d (y+2^d*q) := by
  simpa using familia (List.all_eq_true.mp datos _ e)
#print axioms datos
#print axioms menores
end {nombre}
''', encoding='utf-8')
        informe = compilar(p, destino, entorno)
        assert 'does not depend on any axioms' in informe.splitlines()[1]
        print(informe, flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('destino', 'hormigas', 'tabla'):
        p.add_argument('--'+campo, type=Path, required=True)
    formal(p.parse_args())
