"""Cruce de los mínimos de 373 con los 446 pendientes y dos ventanas en los testigos."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from ventanaBandas import recorrer, salto
from potenciasBandas import evaluar
from centrosDobles import coste
from contrastarDobles import precio, rachas


def centros_pasos(z, w, j, u, a):
    d = j+a
    limite = [3**u << i for i in range(d+1)]
    alto = ((z+1) << d)//3**(w+u)
    bajo = alto-((d+7) << a)//(5*3**u)
    assert bajo > 0
    for y in range(bajo | 1, alto+1, 2):
        v, p, g = y, 0, 1 << a
        for i in range(1, d+1):
            if v % 2:
                g *= 3
                p += 1
                v = 3*v+1
            v //= 2
            if g < limite[i]:
                break
        else:
            h = p-w-u
            if h >= 0:
                m = 3**h*(z+1)-v
                if 1 <= m <= 1 << h:
                    yield y, h, m


def centros_rachas(z, w, j, u, k):
    d, piso = rachas(j, u, k)
    mayor = (2**d*(z+1))//3**(w+u)
    distancia = (d+7)*2**(d-j)//(5*3**u)
    for origen in range(mayor-(1-mayor % 2), mayor-distancia-1, -2):
        v, i, p = origen, 0, 0
        while i < d:
            bit = v & 1
            s = v+bit
            l = min(d-i, (s & -s).bit_length()-1)
            i += l
            p += l*bit
            if p < piso[i]:
                break
            v = (s >> l)*3**(l*bit)-bit
        else:
            h = p-(w+u)
            if h >= 0 and 3**h*(z+1)-(1 << h) <= v < 3**h*(z+1):
                yield origen, h, 3**h*(z+1)-v


def reserva(x, j, u, cortes, pasos):
    z, w = salto(x, j)
    assert 2**j < 3**w and min(z, x) >= 10**9
    assert recorrer(x, z, w, j, u, 14) is None
    assert evaluar(x, j, u, 1024)[1] == u-1
    fila = [x, j, u, z, w]
    inicial = (3**u).bit_length()
    libre = Fraction(1)
    for k in range(cortes):
        a = inicial+k
        sitios = list(centros_pasos(z, w, j, u, a))
        assert sitios == list(centros_rachas(z, w, j, u, k))[::-1]
        c = coste(Fraction(1 << a, 3**u), pasos)
        assert c == precio(u, a, pasos)
        fila.append(len(sitios))
        libre -= len(sitios)*c
    d = j+inicial+cortes
    f = Fraction(3**u, 1 << (d-j))
    cola = (4*f*f)/3+(d+8)*f/5
    assert libre > cola
    return [*fila, libre, cola, libre-cola]


def plazos(op):
    e = op.evidencia
    op.destino.mkdir(exist_ok=False)
    faltan = {r['padre'] for r in leer(e/'recibo16/pendientes.csv')}
    pares = {(v['padre'], v['t']): v for v in leer(e/'siguientes/plazos.csv') if v['padre'] in faltan}
    signo = {v['padre']: v['t'] for v in leer(e/'minimos373.csv') if v['padre'] in faltan}
    dlr = {v['padre']: v for v in leer(e/'siguientes/primeros.csv') if v['padre'] in faltan}
    reloj = {v['padre']: v for v in leer(e/'dobles/primeroH.csv') if v['padre'] in faltan}
    assert len(faltan) == 446 and faltan == set(signo) == set(dlr) == set(reloj)
    assert max((f['rechazo']-16, r) for (r, t), f in pares.items() if signo[r] == t) == (528, 143359)
    assert sum(f['desde'] >= 0 for f in pares.values()) == 495
    cuadro = []
    for b in range(15):
        lista = []
        for r in faltan:
            t = dlr[r][f'nivel{b}']
            assert t == reloj[r][f'nivel{b}']
            f = pares[r, t]
            assert f['desde'] <= b <= f['hasta']
            j = f['rechazo']
            x = r+589824*t
            assert x > j*999 and j <= 688
            if r == 143359:
                assert (t, j) == (3012166, 544)
                y = 1440862894823
                assert salto(x, 526) == (6154623341759, 333)
                assert salto(y, 9) == (6154623341759, 7)
                assert y < x and 2**9*3**326 < 2**526
                j = 526
            lista.append((j-16, r, t))
        (k, r, t), (prev, _, _) = sorted(lista, reverse=True)[:2]
        assert (k, r) == ((526, 98047) if b < 5 else (520, 3943)) and prev < k
        cuadro.append((b, k, r, t, prev))
    escribir(op.destino/'plazos.csv', 'nivel K padre t segundo_tope', cuadro)
    assert salto(5157142856607, 11) == (5507163782911, 7)
    casos = [reserva(r+589824*t, k+15, b+2, op.cortes, op.pasos)
             for b, k, r, t, _ in cuadro if b in (4, 14)]
    campos = [f'c{i}' for i in range(op.cortes)]
    escribir(op.destino/'reservas.csv', 'x j u z w '+' '.join(campos)+' libre cola queda', casos)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('evidencia', 'destino'):
        p.add_argument('--'+nombre, type=Path, required=True)
    for nombre in ('cortes', 'pasos'):
        p.add_argument('--'+nombre, type=int, required=True)
    plazos(p.parse_args())
