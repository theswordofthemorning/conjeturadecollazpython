"""Segundo recuento por celdas y por lectores elegidos, sin importar el estimador."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, paso
from control_revision_ruta import origen
from reloj_terminales import F, recorrido


def color(n):
    exigir(n != 0, n)
    while n % 4 == 0:
        n //= 4
    if n % 2 == 0:
        n = -n//2
    return 1 if n % 4 == 1 else -1


def compatible(p, pruebas):
    return all(color(d*p-u) == v for u, d, v in pruebas)


def trozos(a, m, pruebas):
    # Se inspeccionan prefijos disjuntos del parámetro n, p=a+m*n.
    # Con una sola pregunta pendiente se obtiene la mitad por simetría.
    pendientes = []
    for u, d, v in pruebas:
        x, y = a*d-u, m*d
        while x % 2 == y % 2 == 0:
            x //= 2
            y //= 2
        if y % 4:
            pendientes.append((u, d, v))
        elif color(a*d-u) != v:
            return
    if len(pendientes) > 1:
        for i in (0, 1):
            yield from trozos(a+i*m, m*2, pendientes)
    else:
        yield a, m, pendientes


def testigo(p, H, lista):
    # Búsqueda entera a partir de las hojas altas, con comprobación
    # de la trayectoria en cada candidato aceptado.
    cota = (81*p+21)*3**H//2**H
    libres = set(lista)
    por_ver = list(lista)
    while por_ver:
        x = por_ver.pop()
        antes = [2*x]
        if x % 2:
            antes.append(paso(x))
        if x % 3 == 1:
            antes.append((4*x-1)//3)
        if F(2*x+1) % 4 == 1:
            antes.append(2*x+1)
        for y in antes:
            if y < cota and y not in libres:
                libres.add(y)
                por_ver.append(y)
    estados = libres
    for i in range(H+1):
        nuevos = set()
        for x in estados:
            for d, a, r in ((81, 20, 1), (9, 2, 0)):
                if x % d == a:
                    v = 2*(x//d)+r
                    if v < 2*p+1 and elegido(v):
                        exigir(lista.intersection(recorrido(origen(v), H)[0]), (p, H, v))
                        return v
            if i < H:
                if x % 3 == 2:
                    nuevos.add((2*x-1)//3)
                nuevos.add(2*x)
        estados = nuevos
    return None


def leer(carpeta, H, fin):
    total = Counter()
    casos = {}
    mayores = 0
    with (carpeta/f'celdas{H}').open() as filas:
        for numero, fila in enumerate(filas, 1):
            h, u, mod, clase, peso, *datos = fila.split()
            a, m = int(u), int(mod)
            exigir(int(h) == H and 0 < a < m and m % 8 == 0 and elegido(2*a+1), fila)
            it = iter(map(int, datos))
            pruebas = [(r, d, v*color(d)) for r, d, v in zip(it, it, it, strict=True)]
            masa = Fraction()
            for b, k, pendientes in trozos(a, m, pruebas):
                masa += Fraction(1, k*(1+len(pendientes)))
                # En cuatro enteros consecutivos hay una solución de
                # cualquier pregunta pendiente con argumento no nulo.
                p = next(b+k*i for i in range(4) if compatible(b+k*i, pruebas))
                mayores = max(mayores, p)
                hojas = set(recorrido(81*p+20, H)[0])
                propio = min(map(marca, hojas)) < 2*p+1
                exigir(propio == (clase == 'codigo'), (H, p, clase, hojas))
                if not propio:
                    menor = testigo(p, H, hojas)
                    exigir((menor is not None) == (clase == 'lector'), (H, p, clase, menor))
                for p in range(b, fin, k):
                    if compatible(p, pendientes):
                        exigir(p not in casos, (p, H, fila))
                        casos[p] = clase
            exigir(masa*m == Fraction(peso), (numero, peso, masa*m))
            total[clase] += 8*masa/3
    exigir(sum(total.values()) == 1, total)
    print('control', H, numero, mayores, total['codigo'], total['lector'], total['resto'], flush=True)
    return casos, total


def cotejar(carpeta, H, altura, salida):
    fin = 2 << altura
    casos, total = leer(carpeta, H, fin)
    minimo = {}
    franjas = Counter()
    primero = None
    for v in range(2*fin):
        if not elegido(v):
            continue
        lista = recorrido(origen(v), H)[0]
        if v % 2:
            p = v//2
            propio = min(map(marca, lista)) < v
            otro = min(minimo.get(t, v) for t in lista) < v
            exigir(not propio or otro, (H, v))
            clase = 'codigo' if propio else 'lector' if otro else 'resto'
            exigir(clase == casos.pop(p), (H, v, clase, lista))
            if clase == 'lector' and primero is None:
                primero = min((p, t, minimo[t]) for t in lista if t in minimo)
            franjas[p.bit_length()-1, clase] += 1
        for t in lista:
            minimo.setdefault(t, v)
    exigir(not casos, len(casos))
    print('primera ventaja p, hoja, lector', H, primero)
    for h in range(3, altura+1):
        f, g, r = (franjas[h, x] for x in ('codigo', 'lector', 'resto'))
        exigir(f+g+r == 3*2**(h-3), h)
        fila = dict(serie='radio_lector', fecha='2026-12-17', indice=h, plazo=H,
                    total=f+g+r, formula=f, copa=f+g, ambas=f)
        print(json.dumps(fila, separators=(',', ':')), file=salida)
        if h == altura:
            print('última franja', h, H, f+g+r, f, f+g)
    return total


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--celdas', type=Path, required=True)
    parser.add_argument('--plazos', nargs='+', type=int, required=True)
    parser.add_argument('--altura', type=int, required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    exigir(args.altura >= 3 and all(H >= 0 for H in args.plazos), args)
    with args.salida.open('w') as archivo:
        anterior = None
        for H in args.plazos:
            actual = cotejar(args.celdas, H, args.altura, archivo)
            if anterior is not None:
                print('cambio de ventaja', H, actual['lector']-anterior['lector'])
            anterior = actual
