"""Obtener la primera coincidencia de peso y el residuo mínimo que la conserva."""
import csv
from argparse import ArgumentParser
from pathlib import Path

FASE = Path(__file__).resolve().parents[1]


def leer(nombre):
    with nombre.open(newline='') as datos:
        for fila in csv.DictReader(datos):
            yield {k: int(v) for k, v in fila.items()}


def recorrido(x):
    p = 0
    a = 1
    b = 0
    j = 0
    while True:
        y, r = divmod(a*x+b, 1 << j)
        assert r == 0
        yield y, p
        if y % 2:
            b = 3*b+(1 << j)
            p += 1
            a *= 3
        j += 1


def primera(x, y, l):
    izquierda = recorrido(x)
    derecha = recorrido(y)
    next(derecha)
    primera = None
    for j in range(l+1):
        u, v = next(izquierda), next(derecha)
        if u == v and primera is None:
            primera = j+1
    assert u == v and primera is not None
    return primera, u


def contrastar(op):
    cortes = {f['padre']: f for f in leer(FASE/'evidencia/siguientes/primeros.csv')}
    marcados = {}
    retenidas = []
    for f in leer(op.tabla):
        x, y = f['x'], f['y']
        j, a = f['j'], f['impar']
        assert (x-f['a']) % (a << j) == (y-f['b']) % (a << j) == 0
        n, final = primera(x, y, f['l'])
        assert final == (f['valor'], f['peso'])
        if j != 389:
            continue
        assert a == 3**16 and x < y
        v, u = x-((y >> n) << (n-1)), y % (1 << n)
        assert 0 < v < u and primera(v, u, n-1)[0] == n
        t, r = divmod(f['b'], 589824)
        assert t == cortes[r]['signo']
        cubierto = int(t < cortes[r]['nivel14'])
        assert (r in (327679, 524287)) == bool(cubierto)
        clave = r, t
        if not cubierto:
            assert n > j and u % (1 << j) == f['b']
            previas = marcados.setdefault(clave, [])
            assert all((u-z) % (1 << min(n, k)) for k, z in previas)
            previas.append((n, u))
        retenidas.append((r, t, f['a'], cubierto, n, u, v))
    assert len(retenidas) == 49 and sum(map(len, marcados.values())) == 35
    with op.salida.open('x', newline='') as salida:
        filas = csv.writer(salida, lineterminator='\n')
        filas.writerow('padre,t,otra_base,cubierto14,fecha_origen,origen,visitante'.split(','))
        filas.writerows(sorted(retenidas))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tabla', type=Path, required=True)
    p.add_argument('--salida', type=Path, required=True)
    contrastar(p.parse_args())
