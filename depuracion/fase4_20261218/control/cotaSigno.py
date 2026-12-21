"""Suelo común de clases que admiten palabras a cualquier fecha del filtro."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def unica(archivo, condicion):
    with archivo.open(encoding='utf-8') as f:
        fila, = (q for q in DictReader(f) if condicion(q))
    return {k: int(v) for k, v in fila.items()}


def evaluar(args):
    cuentas = []
    for m, archivo in ((10, args.antes), (11, args.reserva)):
        j, w, z, f, valor = map(int, archivo.read_text(encoding='utf-8').split())
        assert (j, w, z, f) == (16, 16, 3**m-1, 2)
        cuentas.append(valor)
    antes, robustas = cuentas
    e = args.evidencia
    vieja = unica(e/'avisos.csv', lambda q: q['binario'] == '65535')
    assert vieja['modo'] == 1 and vieja['por_visita'] == 0
    assert not any(q.startswith('327679,') for q in (e/'visitasMixtas.csv').read_text().splitlines())
    base = vieja['nuevas_abiertas']
    salida = unica(e/'derecha.csv', lambda q: q['padre'] == '327679' and q['b'] == '14')
    columnas = 3**14-salida['union']
    assert columnas == 3**14-281852
    saldo = robustas-(antes-base)
    assert 0 < saldo <= robustas <= antes <= 2**373
    print('sin_parejas_10,con_parejas_10,reserva,descuento,suelo,columnas')
    print(antes, base, robustas, antes-base, saldo, columnas, sep=',')
    print('tritos,suelo,denominador,suelo_por_10a15')
    for b, f in ((0, 1), (14, columnas)):
        n, d = saldo*f, 2**373*3**b
        c, r = divmod(n*10**15, d)
        assert r and n*10**9 > 113*d
        print(b, n, d, c, sep=',')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('antes', 'reserva', 'evidencia'):
        p.add_argument('--'+campo, type=Path, required=True)
    evaluar(p.parse_args())
