"""Clasificar las dos filas, contrastar la racha larga y cortar por cada trito."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import bloques, salto, visita
from prolongarVisitas import trasladar


def consultar(tabla):
    signo = {f['padre']: f['t'] for f in leer(tabla/'minimos373.csv')}
    lista = []
    for f in leer(tabla/'racha'/'perfilRacha.csv'):
        if f['D'] > f['finito']:
            assert f['finito'] == 0
            r = f['padre']
            lista.append((r, signo[r], f['D']+1, int(f['cierre'] != 0)))
    for f in leer(tabla/'siguientes'/'arboles.csv'):
        if f['nodo'] == 1 and f['minimo'] <= 14 and f['pD'] < 0:
            assert f['local'] == 0
            lista.append((f['padre'], f['t'], 16, 0))
    assert len(lista) == 17
    return sorted(lista)


def auxiliares(r, t, u, extra):
    x = r+589824*t
    j = 389+extra
    z, w = salto(x, j)
    assert w >= 246 and 2**j < 3**w and min(x, z) > 10**9
    assert z % 3 and x <= z
    if extra:
        a, b = salto(x, j-1)
        assert a % 6 == 1
        l = visita(x, a//3, b-1)
        assert l and (3**(b-1-l[0]) << l[1]) <= 2**(j-1)
    datos = [r, t, j, w, z % 3, u-2, x, z]
    for fila, v in ((z//3, w-1), (3*z+z % 3, w+1)):
        p, d, y = visita(x, fila, v)
        assert 0 < y < x and (3**(v-p) << d) <= 2**j
        assert salto(y, d) == (fila, p)
        datos.extend((p, d, y))
    if z % 3 == 2:
        X, J, Z, W = trasladar(x, j, z, w, u, 416, 0)
        assert salto(X, J) == (Z, W) and Z >= X
        assert not visita(X, Z, W+u)
    else:
        assert not visita(x, z, w+u)
        for q in range(2):
            X = x+(q << j)
            a, b = salto(X, j+1)
            assert visita(X, a, b)
    return datos


@lru_cache(maxsize=None)
def tabla_precio(u, k, paso):
    m = (3**u).bit_length()+k
    # Cantidad mínima de impares en cada final de bloque.
    return [next(p for p in range(512) if (3**p << m) >= 3**u << i)
            for i in range(paso, 430, paso)]


def centros(z, w, j, u, k):
    # La comprobación por bloques se completa por sitios sólo en los aciertos.
    paso = 12
    tabla = bloques(paso)[0]
    a = (3**u).bit_length()+k
    d = j+a
    e = 3**(w+u)
    precio = Fraction(1 << a, 3**u)
    alto = ((z+1) << d)//e
    bajo = alto-int((d+7)*precio/5)
    m = (1 << paso)-1
    limites = tabla_precio(u, k, paso)
    assert d < 430 and 1 < bajo
    for y in range(bajo+1-bajo % 2, alto+1, 2):
        v, p = y, 0
        for indice in range(d//paso):
            n, b, c = tabla[v & m]
            p += c
            if p < limites[indice]:
                break
            v = n+(v >> paso)*b
        else:
            v, i = salto(v, d % paso)
            h = p+i-w-u
            if h < 0 or z % 3 == 1 and h > 0:
                continue
            M = 3**h*(z+1)-v
            if not 1 <= M <= 2**h or h and M == 1:
                continue
            n, tres = y, 1 << a
            for l in range(1, d+1):
                if n % 2:
                    n = 3*n+1
                    tres *= 3
                n //= 2
                if tres < 3**u << l:
                    break
            else:
                assert n == v and tres == 3**(p+i) << a
                yield y, h, M


@lru_cache(maxsize=None)
def coste(precio, restante):
    if precio <= 1:
        return Fraction(1)
    if not restante:
        return 1/precio**2
    return coste(precio*2, restante-1)+coste(precio*2/3, restante-1)/3


def ejecutar(op):
    datos, centros_totales, costes = [], [], []
    for r, t, limite, extra in consultar(op.evidencia):
        f = auxiliares(r, t, limite, extra)
        datos.append(f)
        j, w, z = f[2], f[3], f[7]
        for u in range(2, limite+1):
            precio = Fraction(1 << (3**u).bit_length(), 3**u)
            usado = Fraction(0)
            cantidades = []
            for k in range(op.cortes):
                puntos = list(centros(z, w, j, u, k))
                centros_totales.extend((r, u, k, *p) for p in puntos)
                cantidades.append(len(puntos))
                usado += len(puntos)*coste(precio, op.inversos)
                precio *= 2
            cola = 4/(3*precio**2)+(j+(3**u).bit_length()+op.cortes+8)/(5*precio)
            costes.append((r, u, usado, cola, 1-usado-cola, *cantidades))
    escribir(op.salida/'familias.csv', 'padre t j w resto hasta x z pL dL yL pR dR yR', datos)
    escribir(op.salida/'centros.csv', 'padre u k entrada h M', centros_totales)
    cabecera = 'padre u centros cola reserva '+' '.join('n'+str(i) for i in range(op.cortes))
    escribir(op.salida/'costes.csv', cabecera, costes)
    print('Casos', len(datos), 'centros', len(centros_totales), 'columnas', len(costes),
          'reserva mínima', min(f[4] for f in costes))
    assert min(f[4] for f in costes) > 0


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('evidencia', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    for c in ('cortes', 'inversos'):
        p.add_argument('--'+c, type=int, required=True)
    op = p.parse_args()
    ejecutar(op)
