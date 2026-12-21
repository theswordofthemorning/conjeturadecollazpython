"""Comprobar por el núcleo los dos criterios de cima y la dispersión de residuos."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def formal(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    rutas = [str(destino)]
    entorno = dict(os.environ)
    if op.via in ('cimas', 'colas'):
        entorno['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.35.0-rc2'
        base = BASE
        nombres = ['UnSigno', 'FranjaPalabras', 'IntervaloVisita', 'UltimoImpar',
                   'PrecioLibre', 'FinDeRacha', 'BandasLibres', 'MinimoCima',
                   'CimaCiclo', 'DosRachasCima', 'DosRachasSigno', 'ElevarRacha',
                   'OrdenTres', 'ClaseRachas']
        if op.via == 'colas':
            nombres.extend(['ColaDeCima', 'ColaConSigno', 'ResiduoDeCola'])
    else:
        entorno['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.32.2'
        paquetes = (op.paquetes or FASE.parent/'gao20260920/formal/.lake/packages').resolve()
        rutas.extend(str(p) for p in sorted(paquetes.glob('*/.lake/build/lib/lean')) if p.is_dir())
        assert len(rutas) > 1, paquetes
        base = []
        nombres = ['CancelacionPar', 'CuentaPar', 'DesviacionDiadica', 'MediaDiadica']
    entorno['LEAN_PATH'] = os.pathsep.join(rutas)
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    for p in [*base, *(FASE/'lean'/(n+'.lean') for n in nombres)]:
        print(compilar(p, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--via', choices=['cimas', 'pares', 'colas'], required=True)
    p.add_argument('--paquetes', type=Path)
    formal(p.parse_args())
