"""Control de cobertura por copias de los tres ciclos negativos.

Conteo por sufijos de palabras de paridad. Segundo control por residuos
de orígenes. Ejemplo del salón por dos lecturas, hasta la barrera K^30.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contraste_salon import atajo, fases, medir


def palabra(x, largo):
    bits = []
    for _ in range(largo):
        bits.append(str(x % 2))
        x = atajo(x)
    return "".join(bits)


def por_sufijos(d, fantasmas):
    """Mantener las palabras que aún no contienen ninguna copia de d."""
    patrones = {palabra(g, d) for g in fantasmas}
    prefijos = {p[:i] for p in patrones for i in range(d)}
    paso = {}
    for s in prefijos:
        paso[s] = []
        for b in "01":
            t = s+b
            if t in patrones:
                continue
            while t not in prefijos:
                t = t[1:]
            paso[s].append(t)
    estado = Counter({"": 1})
    for _ in range(2*d-1):
        nuevo = Counter()
        for s, cuenta in estado.items():
            for t in paso[s]:
                nuevo[t] += cuenta
        estado = nuevo
    periodo = 2**(2*d-1)
    return len(patrones), periodo-sum(estado.values())


def por_enteros(d, fantasmas):
    total = 0
    for x in range(2**(2*d-1)):
        for _ in range(d):
            if any((x-g) % (1 << d) == 0 for g in fantasmas):
                total += 1
                break
            x = atajo(x)
    return total


def formula(d):
    if d in (6, 7, 8):
        return Fraction((1221, 3329, 8117)[d-6], 2**(2*d-1))
    return Fraction(15*(d+1), 2**(d+1)) - Fraction(1056, 2**(2*d))


def tabla(hasta, directo):
    fantasmas = fases()
    print("d,fases,union,periodo,cuota,por_residuos")
    for d in range(6, hasta+1):
        n, union = por_sufijos(d, fantasmas)
        periodo = 2**(2*d-1)
        cuota = Fraction(union, periodo)
        if n != 15 or cuota != formula(d):
            raise ValueError((d, n, cuota, formula(d)))
        contraste = ""
        if d <= directo:
            contraste = por_enteros(d, fantasmas)
            if contraste != union:
                raise ValueError((d, union, contraste))
        print(d, n, union, periodo, cuota, contraste, sep=",")


def por_palabras(xs, fantasmas):
    """Para cada posición, longitud máxima antes del siguiente desacuerdo."""
    cadena = "".join(str(x % 2) for x in xs)
    largos = [0]*len(xs)
    for g in fantasmas:
        modelo = palabra(g, len(xs))
        for i in range(len(xs)):
            j = largos[i]
            while i+j < len(xs) and cadena.startswith(modelo[:j+1], i):
                j += 1
            largos[i] = j
    final = 0
    cuenta = 0
    while final < len(xs):
        cuenta += 1
        final += largos[final]
    res = dict(impares=cadena.count("1"), tramos=cuenta, suma_larga=max(largos, default=0))
    for d in (6, 12):
        inicios = [i for i, v in enumerate(largos) if v >= d]
        res["copias"+str(d)] = len(inicios)
        res["union"+str(d)] = len({j for i in inicios for j in range(i, i+d)})
    return res


def ejemplo(bits, raiz, limite):
    u = 1 << bits
    t = u + isqrt(raiz*u*u) % u
    x = 212382 + 589824*t
    fantasmas = fases()
    campos = "impares,tramos,suma_larga,copias6,union6,copias12,union12"
    print("bits_t,radicando,lado,K,desde,hasta," + campos)
    for lado, y in (("A", x), ("B", x+1)):
        k = y.bit_length()-1
        barrera = k**30
        xs = []
        while y >= barrera and len(xs) < limite:
            xs.append(y)
            y = atajo(y)
        if y >= barrera:
            raise ValueError("Se agotó el reloj dado")
        for i, j in ((0, len(xs)), (0, min(k, len(xs))), (min(k, len(xs)), len(xs))):
            r = medir(xs[i:j], fantasmas)
            otro = por_palabras(xs[i:j], fantasmas)
            for c, v in otro.items():
                if r[c] != v:
                    raise ValueError((i, j, c, r[c], v))
            print(bits, raiz, lado, k, i, j, *(r[c] for c in campos.split(",")), sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    q = p.add_subparsers(required=True, dest="control")
    t = q.add_parser("tabla")
    t.add_argument("--hasta", type=int, required=True)
    t.add_argument("--directo", type=int, required=True)
    e = q.add_parser("ejemplo")
    e.add_argument("--bits", type=int, required=True)
    e.add_argument("--raiz", type=int, required=True)
    e.add_argument("--limite", type=int, required=True)
    op = p.parse_args()
    if op.control == "tabla":
        if not 5 <= op.directo <= op.hasta or op.hasta < 6:
            p.error("Se requiere hasta ≥ 6 y directo entre 5 y hasta")
        tabla(op.hasta, op.directo)
    else:
        if op.bits < 0 or op.raiz < 0 or op.limite < 1:
            p.error("Usar bits y raíz no negativos y límite positivo")
        ejemplo(op.bits, op.raiz, op.limite)
