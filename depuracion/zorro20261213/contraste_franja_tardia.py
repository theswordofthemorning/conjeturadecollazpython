"""Buscar lectores tempranos de la hoja por inversión sin usar la clase de p."""
import argparse
from hashlib import sha256
from io import StringIO
from pathlib import Path

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir
from control_seis_quintos import ensayo, HojaPequena
from reloj_terminales import recorrido


def padres(b):
    yield 2*b
    if b % 3 == 1:
        yield (4*b-1)//3
    if b % 2 == 1:
        yield (3*b+1)//2
    x = 2*b+1
    r = ((x+1) & -(x+1)).bit_length()-1
    if ((x+1) >> r)*(-1)**r % 4 == 1:
        yield x


def entradas(p, H):
    L = 2**p.bit_length()
    t = 54*p+13
    exigir(recorrido(81*p+20, H)[0] == [t], H)
    maximo = 3**H*(81*(L-1)+21)//2**H-1
    cola, libres = [t], {t}
    while cola:
        for x in padres(cola.pop()):
            if x <= maximo and x not in libres:
                libres.add(x)
                cola.append(x)
    lectores = {}
    estados = libres
    for i in range(H+1):
        nuevos = set()
        for x in estados:
            for m, r, paridad in ((81, 20, 1), (9, 2, 0)):
                if x % m == r and x//m < L:
                    v = 2*(x//m)+paridad
                    if v != 2*p+1 and v not in lectores:
                        exigir(t in recorrido(x, i)[0], (H, i))
                        lectores[v] = i
            if i < H:
                nuevos.add(2*x)
                if x % 3 == 2:
                    nuevos.add((2*x-1)//3)
        estados = nuevos
    return lectores


def contrastar(fichero, H):
    for i, fila in enumerate(fichero.read_text().splitlines()):
        h, c, j, z, extra, valor = fila.split()
        p = int(valor, 16)
        todos = entradas(p, H)
        anterior = min((t for v, t in todos.items() if v <= 2*p), default=-1)
        elegido_antes = min((t for v, t in todos.items() if v <= 2*p and elegido(v)), default=-1)
        esperado = (1, 2, 3, -1)[i//2]
        exigir(anterior == elegido_antes == esperado, (i, anterior, elegido_antes))
        if esperado < 0:
            exigir(not todos, i)
        print('lectores', h, j, z, len(todos), min(todos.values(), default=-1),
              anterior, elegido_antes, flush=True)


def borde(h, c, H, semilla, intentos):
    M = 3**(3*H+18)
    try:
        ensayo(h, c, semilla, intentos, StringIO(), M, 0, (M*M-1).bit_length())
    except HojaPequena as e:
        p = e.indice
        x = 81*p+20
        def menor(t):
            return min(map(marca, recorrido(x, t)[0])) < 2*p+1
        tope = 6*h//5+c
        if not menor(tope):
            print('borde sin descenso', h, e.fecha)
            return
        a, b = -1, tope
        while b-a > 1:
            m = (a+b)//2
            if menor(m):
                b = m
            else:
                a = m
        exigir(not menor(b-1) and menor(b), b)
        print('borde', h, c, H, e.fecha, int(marca(e.hoja)<2*p+1),
              'primer código', b, sha256(hex(p).encode()).hexdigest())
        return
    raise ArithmeticError('se esperaba la pérdida del margen en el borde')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--origenes', type=Path, required=True)
    parser.add_argument('--aislar', type=int, required=True)
    parser.add_argument('--borde', type=int, required=True)
    parser.add_argument('--adicional', type=int, required=True)
    parser.add_argument('--semilla', type=int, required=True)
    parser.add_argument('--intentos', type=int, required=True)
    args = parser.parse_args()
    contrastar(args.origenes, args.aislar)
    borde(args.borde, args.adicional, args.aislar, args.semilla, args.intentos)
