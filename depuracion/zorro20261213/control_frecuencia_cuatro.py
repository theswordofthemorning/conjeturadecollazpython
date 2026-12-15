"""Frecuencia local de las visitas de cuatro antes de uno, con origen fijo."""
from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_reloj_cuatro import firmas
from control_retorno_estrecho import diagrama

AQUI = Path(__file__).resolve().parent
CORTES = (24727, 25781)
MALLA = 768
# None conserva únicamente las palabras sin visitas seguras.
TASAS = {None: 2072, -5: 2082, -3: 2112, -2: 2153, -1: 2232, 0: 2385,
         1: 2666, 2: 3131, 3: 3801, 4: 4638, 6: 6575, 8: 8648}
ESCALAS = (250, 359, 500, 767, 1000, 1293, 1600, 1800, 1900, 1904,
           2000, 2074, 2075, 2100, 2160, 2200, 2204, 2238, 2250, 2300, 2314, 2350, 2374)
LARGOS = (512, 4096, 8192, *CORTES)


def capas():
    a = 3**14*MALLA
    b = 3**14*(MALLA+1)
    c = (1 << 21)*MALLA
    for _ in range(CORTES[-1]+1):
        d = 999999*c
        assert d < 1000000*b <= 3*d and 18*a > 17*c
        alto = 2000000*b > 3*d
        doble = 6*a < 17*c
        sube = 1000000*b <= 2*d
        segura = alto and 16000000*b <= 27*d
        posible = alto and 16*a < 27*c
        yield (alto, doble, sube), segura, posible
        c *= 2
        if sube:
            a *= 3
            b *= 3


def contar(cap, d):
    n, arcos = diagrama(1)
    bajos = {k for k, (_, _, t) in enumerate(sorted(firmas('Una'))) if t in (20, 47)}
    actual = [1]*n
    den = 0
    for f, segura, posible in cap:
        sig = [0]*n
        total = 0
        for k, hijos in arcos[f]:
            if x := actual[k]:
                total += x
                marcado = k in bajos
                if d is None:
                    if segura and marcado:
                        continue
                elif d > 0 and posible and marcado:
                    x <<= d
                elif d < 0 and segura and not marcado:
                    x <<= -d
                for u in hijos:
                    sig[u] += x
        # La suma incluye el filtro final. La última fecha no recibe peso.
        yield total, den
        if d is not None and d < 0 and segura:
            den -= d
        actual = sig


def medir(cap, d, tasa):
    huella = hashlib.sha256()
    gastos = []
    costes = []
    for l, (n, den) in enumerate(contar(cap, d)):
        b = n.bit_length()
        huella.update(den.to_bytes(2, 'big')+b.to_bytes(2, 'big'))
        huella.update(n.to_bytes((b+7)//8, 'big'))
        gastos.append(b-den-tasa*l//10000)
        costes.append((n-1).bit_length()-den)
    minimo = max(((costes[l]+1)*10000+l-1)//l for l in CORTES)
    assert minimo == tasa and max(gastos) <= 20
    assert all(gastos[l] <= -1 for l in CORTES)
    print('Peso, tasa, mínimo, cargo, primer largo, márgenes', d, tasa, minimo,
          max(gastos), gastos.index(max(gastos)), *[-gastos[l] for l in CORTES])
    print('Huella', d, huella.hexdigest())
    return costes


def calendarios(base):
    # Se recuperan las máscaras interiores históricas con h=85.
    salida = []
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        sql = """SELECT resto,formula,copa FROM fase3clases
                 WHERE serie='abc_patrones_cuatro' AND indice=? AND plazo=57"""
        for b in (134, 180, 218):
            reloj = [j for j in range(85, b+1) if any(
                3*(1 << j) < 2*3**p and 16*3**p < 27*(1 << j) for p in range(j+1))]
            mascaras = sorted((int(x), f, a) for x, f, a in db.execute(sql, (b,)))
            assert reloj[0] == 85 and reloj[-1] == b
            assert [x for x, _, _ in mascaras] == list(range(1 << (len(reloj)-2)))
            patrones = []
            for x, f, a in mascaras:
                dias = [85]+[j for k, j in enumerate(reloj[1:-1]) if (x >> k) & 1]+[b]
                assert f == 1 and a in (0, 1)
                patrones.append(dias)
            salida.append((b, patrones))
            print('Fechas y máscaras de la base', b, len(mascaras), *reloj)
    return salida


def tramos(base):
    puntos = []
    for b, visitas in calendarios(base):
        n = b-84
        xs = list(range(len(visitas)))
        cortes = {n, n-1}
        for t in range(32, n, 16):
            cortes.update((t, t+1))
        previo = set()
        for t in sorted(cortes, reverse=True):
            codigos = []
            k = (t+15)//16
            for dias in visitas:
                # Las k fechas caben en algún tramo de t fechas si sus extremos
                # distan menos de t. El tramo puede desplazarse hasta el borde.
                f = len(dias) >= k and dias[k-1] < 85+t
                c = any(y-x < t for x, y in zip(dias, dias[k-1:]))
                codigos.append(int(f)+2*int(c))
            cubren = {x for x in xs if codigos[x]}
            print('Tramo, largo, F, unión, quedan, entran, salen', b, t, codigos.count(3),
                  len(cubren), len(xs)-len(cubren), len(cubren-previo), len(previo-cubren))
            puntos.append(punto('abc_tramo_cuatro', b, n-t, xs, codigos))
            previo = cubren
    return puntos


def ventanas(costes, cap):
    # Cada k pregunta si se cubre al menos una de las dos colas de la distribución.
    puntos = []
    for l in LARGOS:
        xs = list(range(1+sum(posible for _, _, posible in cap[:l])))
        for g in ESCALAS:
            ys = []
            for k in xs:
                lineal = min(costes[d][l]-d*k for d in (-1, 1))
                ajustado = min(costes[d][l]-d*k for d in TASAS if d)
                if k == 0:
                    ajustado = min(ajustado, costes[None][l])
                ys.append(int(10000*lineal <= g*l)+2*int(10000*ajustado <= g*l))
            puntos.append(punto('abc_ventana_cuatro', l, g, xs, ys))
            if g in (250, 1900, 2075, 2250, 2374):
                print('Ventana, tasa, N, F, unión, quedan', l, g, len(xs), ys.count(3),
                      len(xs)-ys.count(0), ys.count(0))
    return puntos


def asegura(b, g, d):
    if d > 0:
        return (10*b-1)*25*d >= 251*(TASAS[d]+3-g)
    return (10*b+1)*25*(-d) <= 249*(g-3-TASAS[d])


def frecuencias():
    puntos = []
    for lado, nombre, m in ((-1, 'pocas', 150), (1, 'muchas', 1072)):
        xs = list(range(m+1))
        for g in ESCALAS:
            ys = []
            for b in xs:
                f = asegura(b, g, lado)
                c = any(asegura(b, g, d) for d in TASAS if d and d*lado > 0)
                if lado < 0 and b == 0 and g >= TASAS[None]+3:
                    c = True
                ys.append(int(f)+2*int(c))
            assert 1 not in ys
            puntos.append(punto('abc_'+nombre+'_cuatro', m, g, xs, ys))
            print('Frecuencia, tasa, F, unión, quedan', nombre, g, ys.count(3),
                  len(xs)-ys.count(0), ys.count(0))
    return puntos


def ejecutar(base):
    puntos = tramos(base)
    cap = list(capas())
    assert 3**306 < 2**485 and 3**665 > 2**1054
    assert MALLA*(3**665 << 485) < (MALLA+1)*(3**306 << 1054)
    assert 3**15601 < 2**24727 and 3**16266 > 2**25781
    assert MALLA*3**665 < (MALLA+1) << 1054
    costes = {d: medir(cap, d, tasa) for d, tasa in TASAS.items()}
    puntos.extend(ventanas(costes, cap))
    puntos.extend(frecuencias())
    for s in sorted({p['serie'] for p in puntos}):
        grupo = [p for p in puntos if p['serie'] == s]
        print(s, len(grupo), sum(p['total'] for p in grupo))
    print('Puntos, votos', len(puntos), sum(p['total'] for p in puntos))
    return puntos


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    filas = ejecutar(args.base)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
