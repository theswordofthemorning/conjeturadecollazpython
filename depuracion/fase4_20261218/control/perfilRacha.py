"""Evaluar tres pruebas de visita y la obstrucción por cola de unos."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import salto


def niveles(f):
    z, w, x, j = (f[c] for c in ('z', 'w', 'x', 'j'))
    assert salto(x, j) == (z, w) and z % 3 and x >= 10**9
    respuesta = []
    for k, v, a in (('D', w, z), ('L', w-1, z//3), ('R', w+1, 3*z+z%3)):
        p, d, y = (f[c+k] for c in ('p', 'd', 'y'))
        assert 0 < v <= 900 and (x-2)*3**v <= (a << j) <= (x+1000)*3**v
        if p == -1:
            assert d == -1 and y == 0
            respuesta.append(15)
        else:
            assert 0 < y < x and salto(y, d) == (a, p)
            assert p <= v+16 and 3**v << d <= 3**p << j
            respuesta.append(max(0, p-v-2))
    return respuesta


def ambos(t):
    d, l, r = t
    return min(d, max(l, r))


def verificar(op):
    # Si el precio es estricto consume menos de x en el representante.
    # Verificación uniforme para los tres destinos de cada fila.
    for delta in range(-16, 901):
        a = 3**max(delta, 0)
        b = 3**max(-delta, 0)
        while 2*a < b:
            a *= 2
        while a >= b:
            b *= 2
        assert a < b <= 2*a and a*(10**9+1000) < b*10**9
    visitas = {f['padre']: f for f in leer(op.evidencia/'visitasCompletas.csv')}
    datos = defaultdict(dict)
    for f in leer(op.casos):
        r, c, n = (f[k] for k in ('padre', 'cero', 'n'))
        h = visitas[r]
        assert (c, n) not in datos[r]
        assert 246 <= h['peso'] <= 262 and f['w'] == h['peso']+n and f['j'] == 389+c+n
        q, a = divmod(f['x']-h['origen'], 3**16 << 389)
        assert a == 0 and 0 <= q < 2**(n+c)
        z = h['destino']+3**(h['peso']+16)*q
        if c:
            assert c == 1 and z % 2 == 0
            z //= 2
        assert (z+1) % 2**n == 0 and f['z']+1 == ((z+1) >> n)*3**n
        datos[r][c, n] = f
    assert len(visitas) == len(datos) == 6800
    perfiles = []
    for r in sorted(visitas):
        casos = datos[r]
        inicio = casos[0, 0]
        corto = niveles(inicio)
        assert [inicio[a+'D'] for a in ('p', 'd', 'y')] == [visitas[r][a] for a in ('p', 'd', 'socio')]
        assert inicio['x'] < 1 << 389
        libre = ambos(corto)
        for k in 'DLR':
            if inicio['p'+k] >= 0:
                assert inicio['y'+k] > 0
        if r == 248511:
            # El signo 0 queda resuelto en 389. El bit 1 llega a 390.
            impar = casos[0, 1]
            assert inicio['z'] % 6 == 1 and impar['x'] == inicio['x']
            assert corto == [15, 0, 15] and ambos(niveles(impar)) == 0
            libre = 0
        larga = niveles(casos[0, 416])
        if r == 138399:
            # Una primera salida por cero evita el pase directo.
            assert inicio['z'] % 6 == 4 and corto == [15, 15, 0] and ambos(larga) == 0
            larga = niveles(casos[1, 416])
        assert libre == ambos(larga)
        perfiles.append((r, *corto, ambos(corto), int(r == 138399), *larga, libre))
    escribir(op.salida/'perfilRacha.csv',
             'padre D L R cierre cero D416 L416 R416 finito', perfiles)
    balance = []
    for b in range(15):
        directo = sum(t[1] <= b for t in perfiles)
        corto = sum(t[4] <= b for t in perfiles)
        todo = sum(t[-1] <= b for t in perfiles)
        assert todo == corto+1
        balance.append((b, directo, corto, todo, len(perfiles)-todo))
    escribir(op.salida/'clasesRacha.csv', 'nivel directo cierre finito reserva', balance)
    print('Nivel, directo, cierre, finito, reserva')
    print(balance[0], balance[-1])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('casos', 'evidencia', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    verificar(p.parse_args())
