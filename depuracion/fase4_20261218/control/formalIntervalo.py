"""Comprobar la ventana y todos los visitantes obtenidos mediante ella."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar
from inicioDesdeCero import leer


def verificar(args):
    destino = args.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    for p in [*BASE, *(FASE/'lean'/(k+'.lean') for k in
                       ('FranjaPalabras', 'IntervaloVisita', 'AvisoPrevio'))]:
        print(compilar(p, destino, entorno), flush=True)
    citas = []
    for v in leer(args.tabla):
        if v['tritos'] < 0:
            continue
        j, d = v['j0'], v['d0']
        delta = v['p']-v['peso']
        assert v['tritos'] == max(0, delta-2)
        a, b = 2**max(16-j, 0)*3**max(delta, 0), 2**max(16-j, 0)*3**max(-delta, 0)
        q, x = divmod(v['origen'], (1 << j)*a)
        y = v['socio']-q*(1 << d)*b
        assert v['origen'] == v['padre']+589824*v['t'] and 0 < y < x
        citas.append((j, d, x, y, a, b))
    assert len(citas) == 1361
    for i in range(0, len(citas), 50):
        nombre = f'CompruebaIntervalo{i//50:02}'
        filas = ',\n'.join('  '+str(t) for t in citas[i:i+50])
        ruta = destino/(nombre+'.lean')
        ruta.write_text(f'''import AvisoPrevio
namespace {nombre}
open AvisoPrevio
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def datos : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
{filas}]
theorem calculo : datos.all vale = true := by decide +kernel
#print axioms calculo
end {nombre}
''', encoding='utf-8')
        r = compilar(ruta, destino, entorno)
        assert 'does not depend on any axioms' in r.splitlines()[-1]
        print(r, flush=True)
    print('Familias comprobadas', len(citas))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--tabla', type=Path, required=True)
    verificar(p.parse_args())
