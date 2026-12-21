"""Comprueba con Lean las dos clases de encuentro para cada fila del censo."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import csv
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import FASE, BASE, compilar, ejecutar


def agrupar(destino, i, datos):
    nombre = f'Vecinos{int(i):03}'
    ruta = destino/(nombre+'.lean')
    filas = ',\n'.join(f'    ({r},{t},{n},{u},{v})' for r, t, n, u, v in datos)
    ruta.write_text(f'''import HormigasMuestra
namespace {nombre}
open HormigasMuestra
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def filas : List (Nat × Nat × Nat × Nat × Nat) := [
{filas}]
theorem todas : filas.all vale = true := by decide +kernel
theorem cubre {{r t n u v : Nat}} (h : (r,t,n,u,v) ∈ filas) :
    n≤155 ∧ u<2^n ∧ v<2^n ∧
    ∀ q, Bueno (389+n) (punto r t (u+2^n*q)) ∧
      Bueno (389+n) (punto r t (3^14*(v+2^n*q))) :=
  censo (List.all_eq_true.mp todas _ h)
#print axioms todas
#print axioms cubre
end {nombre}
''', encoding='utf-8')
    return ruta


def verificar(args):
    destino = args.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip())
    for ruta in [*BASE[:2], FASE/'lean'/'HormigasMuestra.lean']:
        print(compilar(ruta, destino, entorno), flush=True)
    with args.tabla.open(encoding='utf-8') as f:
        filas = [tuple(int(a[k]) for k in ('padre', 't', 'pasos', 'q0', 'q14'))
                 for a in csv.DictReader(f)]
    with args.minimos.open(encoding='utf-8') as f:
        pares = [(int(a['padre']), int(a['t'])) for a in csv.DictReader(f)]
    if len(set(pares)) != 6800 or [a[:2] for a in filas] != pares:
        raise ValueError('No coinciden los 6800 pares')
    tamano = 50
    rutas = [agrupar(destino, i//tamano, filas[i:i+tamano])
             for i in range(0, len(filas), tamano)]

    def probar(ruta):
        salida = compilar(ruta, destino, entorno)
        if 'does not depend on any axioms' not in salida or '.cubre' not in salida:
            raise ValueError(salida)
        return salida

    with ThreadPoolExecutor(max_workers=args.trabajos) as cola:
        for informe in cola.map(probar, rutas):
            print(informe, flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--tabla', type=Path, required=True)
    p.add_argument('--minimos', type=Path, required=True)
    p.add_argument('--trabajos', type=int, required=True)
    verificar(p.parse_args())
