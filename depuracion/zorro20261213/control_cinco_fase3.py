"""Presupuesto de cinco pasos y transferencia a otra primera fusión."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from bisect import bisect_right
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import FECHA
from control_coste import recuperar
from control_franjas import arista
from control_picos import contar, piso, visita
from control_reinicios import paso


def proyectar(h, largo, continuar=None, cortar=None):
    # Los dos pesos son p, p+1-z. Cada palabra izquierda decide una
    # clase de orígenes módulo 2^h. Sólo se expande hasta largo.
    @lru_cache(None)
    def sufijos(i, z, c, p):
        if (z,c) == (1,0):
            return int(i == h)
        if i == h:
            return 0
        return sum(sufijos(*estado) for _, estado in hijos(i,z,c,p))

    def hijos(i,z,c,p):
        for a in (0,1):
            j,d = arista(z,c,a)
            r = p+a
            if not (0 <= j <= 4 and 0 <= d <= 28):
                continue
            if 3**r >= 2 << i and 3**(r+int(j==0)) <= 17 << i:
                assert d or j == 1
                yield a, (i+1,j,d,r)

    inicio = (0,1,1,0)
    total = sufijos(*inicio)
    # En cada estado se guardan máximos separados de los términos
    # constantes en los numeradores binarios. Es una cota superior.
    capa = {inicio:(0,1)}
    for i in range(h):
        sig = {}
        for estado, (u,v) in capa.items():
            for a, nuevo in hijos(*estado):
                if not sufijos(*nuevo):
                    continue
                _,z,c,p = nuevo
                b = (a+estado[2]) % 2
                q = p+1-z
                U,V = sig.get(nuevo,(0,0))
                U = max(U,3**a*u+(a << i))
                V = max(V,3**b*v+(b << i))
                minimo = 1989627
                assert max(3**p*minimo+U, 3**q*minimo+V) <= 17*minimo << i
                sig[nuevo] = U,V
        capa = sig
    def prefijos(estado, palabra, r=0, x=0):
        i,_,_,p = estado
        if cortar is not None and cortar(i,r,x,p):
            assert recuperar(palabra) == r
            yield (i,r), sufijos(*estado)
            return
        if continuar is not None and len(palabra) == 66 and recuperar(palabra) not in continuar:
            return
        if len(palabra) == largo:
            assert cortar is None, (h, estado, palabra)
            n = recuperar(palabra)
            assert n % (1 << 21) == 1989627
            yield n, sufijos(*estado)
            return
        for a, hijo in hijos(*estado):
            if sufijos(*hijo):
                if cortar is None:
                    yield from prefijos(hijo, palabra+str(a))
                else:
                    bit = a ^ (x % 2)
                    yield from prefijos(hijo, palabra+str(a), r+(bit << i), paso(x+bit*3**p))
    multiplicidades = dict(prefijos(inicio,''))
    if continuar is None:
        assert sum(multiplicidades.values()) == total
    else:
        control = Counter()
        for n, cantidad in multiplicidades.items():
            control[n % (1 << 66)] += cantidad
        assert control == continuar
    return multiplicidades


@lru_cache(None)
def menor(i, r):
    x, p = r, 0
    for _ in range(i):
        p += x % 2
        x = paso(x)
    j = visita(r, i, x, p)
    minimo = 13 if j is None else j
    assert minimo == por_clases(i,r,x,p)
    return minimo


def fechas(n, largo):
    resultado = {}
    for i in range(1, largo+1):
        r = n % (1 << i)
        j = menor(i,r)
        for tope in (1,4,5,12):
            if j <= tope:
                resultado.setdefault(tope, i)
    return tuple(resultado.get(t,largo+1) for t in (1,4,5,12))

@lru_cache(None)
def tabla(j):
    # T^j(s+2^j v)=u+3^a v. Para un residuo fijo de u módulo 3^a
    # guardar todas las ordenadas de la inversa, incluidas las negativas.
    clases = defaultdict(list)
    for s in range(1 << j):
        u, a = s, 0
        for _ in range(j):
            a += u % 2
            u = paso(u)
        t, y = divmod(u, 3**a)
        clases[a,y].append(s-(t << j))
    return {k: sorted(v) for k,v in clases.items()}


def por_clases(i, r, x, p):
    for j in range(min(i,12)+1):
        for a in range(min(j,p)+1):
            if 3**(p-a) << j > 1 << i:
                continue
            t, y = divmod(x, 3**a)
            valores = tabla(j).get((a,y), ())
            u = t << j
            pos = bisect_right(valores,-u)
            if pos < len(valores) and valores[pos]+u < r:
                return j
    return 13


@lru_cache(None)
def forma(i, r):
    x, y, p, q = r, r+1, 0, 0
    for _ in range(i):
        p, q = p+x%2, q+y%2
        x, y = paso(x), paso(y)
    if x % 81 != 20 or y != x+6 or p != q or p < 4:
        return False
    s = (x-20)//81
    return 32*s+7 < r <= 48*s+11 and 32*3**(p-4) <= 1 << i <= 48*3**(p-4)


def control(base, salida, hasta):
    piso(hasta)
    totales = contar(hasta)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        previas = db.execute("""SELECT indice,resto FROM fase3clases
            WHERE serie='abc_afines' AND plazo=27""").fetchall()
    anteriores = Counter((h,int(x) % (1<<66)) for h,x in previas)
    filas = []
    for h, total in sorted(totales.items()):
        proyectadas = proyectar(h,66)
        assert sum(proyectadas.values()) == total
        if h <= 107:
            assert proyectadas == {x:p for (k,x),p in anteriores.items() if k == h}
        pares = Counter()
        primeras = Counter()
        for r, cantidad in sorted(proyectadas.items()):
            uno, cuatro, cinco, doce = fechas(r,66)
            marca = next((i for i in range(5,67) if forma(i,r % (1 << i))),67)
            assert uno == cuatro and min(cuatro,marca) == cinco == doce
            pares[cuatro,cinco] += cantidad
            if cinco < cuatro:
                primeras[cinco,r % (1 << cinco)] += cantidad
            filas.append(dict(fecha=FECHA, indice=h, resto=str(r), cantidad=cantidad,
                              uno=uno, cuatro=cuatro, cinco=cinco, doce=doce, forma=marca))
        print('H, prefijos, clases', h,len(proyectadas),total)
        print('Fechas con cuatro y cinco, clases (67 significa sin visita hasta 66)',
              sorted(pares.items()))
        print('Primeras exclusivas (fecha, resto), clases',sorted(primeras.items()))
    print('Prefijos revisados por inversas y por residuos',menor.cache_info().misses)
    salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                      encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, required=True)
    parser.add_argument('--hasta', type=int, choices=(107,126), required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    control(args.base, args.salida, args.hasta)
