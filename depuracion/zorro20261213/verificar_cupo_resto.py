"""Segundo recuento por entradas a cada terna y segundo certificado logarítmico."""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import defaultdict
from pathlib import Path
import re

AQUI = Path(__file__).resolve().parent


def diagrama(nombre):
    # Reconstrucción mediante sitios enteros con la paridad correcta.
    ternas = set()
    for fila in (AQUI/(nombre+'Datos.lean')).read_text(encoding='utf-8').splitlines():
        if fila.lstrip().startswith('⟨'):
            ternas.add(tuple(map(int, re.findall('[0-9]+', fila)[:3])))
    orden = {k: i for i, k in enumerate(sorted(ternas))}
    n = len(orden)
    assert n == (190 if nombre == 'Una' else 102)
    padres = defaultdict(list)
    tipo = []
    for (z, c, t), indice in orden.items():
        tipo.append(int(z == 0)+2*int(t % 3 == 2))
        for x in (8100+t, 8181+t):
            y = 3*x+c if z == 0 else (x+c)//3**(z-1)
            assert z == 0 or y*3**(z-1) == x+c
            j = z+x % 2-y % 2
            u = (3*x+1)//2 if x % 2 else x//2
            v = (3*y+1)//2 if y % 2 else y//2
            d = v-3*u if j == 0 else 3**(j-1)*v-u
            clave = j, d, u % 81
            if clave in orden:
                padres[orden[clave]].append(indice+n*(x % 2))
    return tipo, padres


def limites(escala, hasta):
    # En el paso s sólo hay que mirar los cinco pesos de a-1 a a+3,
    # donde 3^a <= 2^s < 3^(a+1). Los demás no pueden cruzar el marco.
    a = 0
    for s in range(hasta+1):
        if 3**(a+1) <= 1 << s:
            a += 1
        capa = {}
        for e in range(max(a-1, 0), min(a+3, s)+1):
            num = escala << s
            den = 3**e
            capa[e] = (999999*num//(1000000*den), 2999997*num//(2000000*den),
                       (17*num-1)//(2*den), (17*num-1)//(6*den))
        yield capa


def recuento(nombre, escala, hasta):
    tipo, padres = diagrama(nombre)
    n = len(tipo)
    vacia = [0]*n
    mascaras = {}
    for alta in (0, 1):
        for derecha in (0, 1):
            mascaras[alta, derecha] = [
                (i, padres[i]) for i in range(n)
                if (alta or tipo[i] < 2) and (derecha or tipo[i] % 2 == 0) and padres[i]]
    totales = [0]*(hasta+1)
    capas = list(limites(escala, hasta))
    for b in range(escala-1, 17*escala//2):
        # Para el piso 3/2 se precisa b+1 > 1.4999985*escala.
        origen = [int((b >= 3*escala//2-1 or t < 2) and
                      (6*b < 17*escala or t % 2 == 0)) for t in tipo]
        totales[0] += sum(origen)
        previo = {0: origen}
        for s in range(1, hasta+1):
            act = {}
            for e, (a, c, d, f) in capas[s].items():
                if not a <= b <= d or (e not in previo and e-1 not in previo):
                    continue
                lista = previo.get(e, vacia)+previo.get(e-1, vacia)
                v = vacia.copy()
                for i, opciones in mascaras[b >= c, b <= f]:
                    for k in opciones:
                        v[i] += lista[k]
                totales[s] += sum(v)
                act[e] = v
            previo = act
    return totales

def revisar(archivo):
    filas = archivo.read_text(encoding='utf-8').splitlines()[1:]
    assert len(filas) == 1024
    tablas = {}
    for col, (nombre, escala, hasta) in enumerate([
            ('Una', 16, 511), ('MarcaCuatro', 16, 511),
            ('Una', 32, 1023), ('MarcaCuatro', 32, 1023)], 1):
        t = recuento(nombre, escala, hasta)
        for i in range(hasta+1):
            fila = filas[i].split()
            assert i == int(fila[0]) and t[i] == int(fila[col]), (i, t[i], fila[col])
        tablas[nombre, escala] = t
        print('Cupos verificados', nombre, escala, hasta+1)
    return tablas


def alternada(m, unidad):
    # log(1+1/m) por la serie alternada. El error de redondeo es
    # menor que una unidad por sumando y el resto menor que otra.
    p, k, signo, s = unidad//m, 1, 1, 0
    while p:
        s += signo*(p//k)
        k += 1
        p //= m
        signo = -signo
    return s, k


def vecinas():
    unidad = 1 << 8500
    limite = 1 << 4096
    a, ea = alternada(2, unidad)
    b, eb = alternada(3, unidad)
    # log 2 = a+b, log 3 = 2a+b en unidades de la tabla.
    margen = (3*ea+2*eb)*limite
    x, y = a, a+b
    p, q, r, s = 1, 1, 0, 1
    salida = [(s, (unidad-1)//(y-margen)+1)]
    pasos = maximo = 1
    while q+s <= limite:
        assert p*s-q*r == 1 and min(x, y) > margen
        if x > y:
            n = min(x//y, (limite-q)//s)
            x, p, q = x-n*y, p+n*r, q+n*s
        else:
            n = min(y//x, (limite-s)//q)
            # Sólo los extremos del lote son necesarios para una cota
            # uniforme porque (s+jq)(y-jx-margen) es cóncava.
            for j in (0, n):
                alto = (s+j*q)*(y-j*x-margen)
                assert alto > 0
                maximo = max(maximo, (unidad-1)//alto+1)
            for j in range(1, n+1):
                if s+j*q > 1 << 512:
                    break
                salida.append((s+j*q, (unidad-1)//(y-j*x-margen)+1))
            y, r, s = y-n*x, r+n*p, s+n*q
        assert n > 0
        pasos += n
    assert p*s-q*r == 1 and min(x, y) > margen
    assert maximo == 3013 and max(q, s) <= limite < q+s
    print('Mediantes, techo G/q', pasos-1, maximo)
    return salida


def comprobar(tablas, bajas):
    for nombre, a, b in [('Una', 9, 32), ('MarcaCuatro', 4, 25)]:
        for l in range(512, 1024):
            assert (tablas[nombre, 32][l]+l+22)**b < 2**(a*l)
        t = tablas[nombre, 16]
        excluidas = []
        for l in range(53, 512):
            n = t[l]
            k = n+l+21
            r = max(6000000000000000000, 2**(l+9)+1)
            assert 256*(n+21) <= r and k <= 2**512
            _, g = bajas[bisect_right(bajas, (k+1,))-1]
            assert 2*(k+1)*(g+1) < 9*r
            if (k+1)*(g+1) >= 3*r:
                excluidas.append(l)
        assert excluidas == ([53, 54] if nombre == 'Una' else [])
        print('459 longitudes cortas y 512 largas comprobadas', nombre)


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--cupos', type=Path, default=AQUI/'cupos_resto.txt')
    args = lector.parse_args()
    comprobar(revisar(args.cupos), vecinas())
