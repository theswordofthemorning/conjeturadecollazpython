"""Cruzar inversión de la segunda hoja y dos visitas ordinarias tempranas."""
import argparse

from contraste_franja_tardia import padres
from control_aislamiento_quinto import exponente
from control_regreso_total import exigir, paso
from reloj_terminales import F, recorrido

def escoger(R, B, m, a, alto):
    z = 2**(R+B+3)
    k = (2**(B+1)*pow(3, 1-B, 4)-1)*pow(3, -R, 2**(B+3))
    p0 = (2**R*k-21)*pow(81, -1, z) % z
    p0 += z*((a-p0)*pow(z, -1, m) % m)
    h = (m*z).bit_length()+3
    p = 2**h+(p0-2**h) % (m*z)
    if alto:
        p += (2**(h+1)-1-p)//(m*z)*(m*z)
    return p


def lectores(p, t, E):
    N = 2**p.bit_length()
    topes = [81*(N-1)+21]
    for _ in range(E):
        topes.append(3*topes[-1]//2)
    cola, libres = [t], {t}
    while cola:
        for z in padres(cola.pop()):
            if z+1 <= topes[-1] and z not in libres:
                libres.add(z)
                cola.append(z)
    v = {}
    estados = libres
    total = 0
    for i in range(E+1):
        nuevos = set()
        total += len(estados)
        for x in estados:
            for m, r, paridad in ((81, 20, 1), (9, 2, 0)):
                if x % m == r and x//m < N:
                    v.setdefault(2*(x//m)+paridad, i)
            if i < E:
                if 2*x+1 <= topes[E-i-1]:
                    nuevos.add(2*x)
                if x % 3 == 2:
                    nuevos.add((2*x-1)//3)
        estados = nuevos
    return v, total


def medir(R, B, m, a, alto):
    E = R+B-1
    p = escoger(R, B, m, a, alto)
    x = 81*p+20
    t = (3**R*((x+1)//2**R)-1)//2
    s = 54*p+13
    exigir((2*t+1) % 4 == 3 and F(t)%4 == 3 and (t+1) % 2**(B+1) == 2**B, R)
    exigir(recorrido(x, E)[0] == [s,t], (R,B))
    v, total = lectores(p, t, E)
    exigir(v.pop(2*p+1) == R-1, R)
    return p, t, v, total

def visitas(p, z, plazo):
    N = 2**p.bit_length()
    maximos = [81*N]
    for _ in range(plazo):
        maximos.append(3*maximos[-1]//2)
    actual = {z}
    for j in range(plazo+1):
        nuevos = set()
        for x in actual:
            if x % 9 == 2 and x//9 < N:
                yield 2*(x//9), j
            if x % 81 == 20 and x//81 < N:
                yield 2*(x//81)+1, j
            if j < plazo:
                if 2*x+1 <= maximos[plazo-j-1]:
                    nuevos.add(2*x)
                if x % 3 == 2:
                    nuevos.add((2*x-1)//3)
        actual = nuevos


def contrastar(R, B, m, a, alto, nombre, U):
    p, t, v, total = medir(R, B, m, a, alto)
    x = 81*p+20
    exigir(p % m == a and p % 8 == 3, B)
    predichos = {}
    tipos = [set(), set()]
    base = x
    for _ in range(U):
        base = paso(base)
    for tipo, z in enumerate((base, 2*paso(base)+1)):
        for codigo, i in visitas(p, z, B+U+tipo):
            if codigo == 2*p+1:
                continue
            tipos[tipo].add(codigo)
            fecha = i+R-U-1-tipo
            predichos[codigo] = min(fecha, predichos.get(codigo, fecha))
            y = (81*(codigo//2)+20) if codigo % 2 else 9*(codigo//2)+2
            exigir(54*p+13 in recorrido(y, i)[0], (B, i))
            exigir(t not in recorrido(y, fecha-1)[0] and t in recorrido(y, fecha)[0], fecha)
    exigir(predichos == v, (nombre, R, B, alto, len(predichos), len(v)))
    if nombre == 'aislado':
        exigir(not v, (R, B))
    if nombre == 'segunda':
        exigir(tipos[1]-tipos[0], B)
    arriba = sum(c > 2*p+1 for c in v)
    print(nombre, R, B, U, int(alto), p.bit_length()-1, total, len(v), arriba,
          len(tipos[0]), len(tipos[1]-tipos[0]), min(v.values(), default=-1), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bloques', type=int, nargs='+', required=True)
    parser.add_argument('--bordes', type=int, nargs='+', required=True)
    args = parser.parse_args()
    exigir(min(args.bloques) >= 2 and min(args.bordes) >= 3, args)
    for B in args.bloques:
        R = 24*B+103
        for alto in (False, True):
            contrastar(R, B, 27, 12, alto, 'entrada', 4*B+5)
            contrastar(R, B, 3**exponente(R+B-1), 0, alto, 'aislado', 4*B+5)
    contrastar(439, 14, 19683, 4341, False, 'segunda', 61)
    for R in args.bordes:
        contrastar(R, 4, 27, 12, False, 'borde', 1)
