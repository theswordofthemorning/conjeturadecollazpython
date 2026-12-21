"""Codex B. Medida de columnas prohibidas y cota de las que faltan."""
from collections import defaultdict, Counter
from argparse import ArgumentParser
from decimal import Decimal, getcontext
from fractions import Fraction as F
from pathlib import Path
from csv import writer
getcontext().prec = 45
PADRES = [65535, 262143, 327679, 458751, 524287]


def primeras(q, D):
    """Lectura inversa de W, estado (2^t W - c)/3^p."""
    def recorrer(t, p, c):
        if 3**(p+2) > 2**(t+q):
            assert p > 0
            yield p, c*pow(2, -t, 3**p) % 3**p
        elif p < D and 2**(t+D-p+q) < 3**(D+2):
            yield from recorrer(t+1, p, c*2)
            yield from recorrer(t+1, p+1, c*2+3**p)
    yield from recorrer(0, 0, 0)


def cuenta(q, D, L):
    """Contar palabras hasta largo L, y pagar el resto por Kraft."""
    inicio = {0:1}
    cortas = Counter()
    largas = Counter()
    for t in range(1, L+1):
        sigue = defaultdict(int)
        for p, n in inicio.items():
            for d in (p, p+1):
                if 3**(d+2) > 2**(t+q):
                    (cortas if d <= D else largas)[d] += n
                else:
                    sigue[d] += n
        inicio = sigue
    resto = F(81*sum(n*3**p for p,n in inicio.items()), 4**(q+L))
    largo = sum((F(n, 3**d) for d,n in largas.items()), F(0))
    corto = sum((F(n, 3**d) for d,n in cortas.items()), F(0))
    assert corto + largo + resto <= F(81, 4**q)
    return cortas, largo + resto


def repartir(p, Q):
    grupos = defaultdict(list)
    largos = Counter()
    with p.open() as f:
        for linea in f:
            a, q, b, k, m, l = map(int, linea.split())
            assert 4 <= q <= Q and 9*(b+1) <= (a+1)*2**q
            grupos[a,q].append(b)
            largos[q] = max(largos[q], l)
    return grupos, largos


def guardar(p, cabecera, datos):
    with p.open('w', newline='') as f:
        w = writer(f, lineterminator='\n')
        w.writerow(cabecera.split())
        w.writerows(datos)


def evaluar(op):
    D, Q, L = op.tritos, op.corte, op.pasos
    assert 4 <= Q <= 30 and 2 <= D <= 18 and 3**(D+2) < 2**L
    grupos, largos = repartir(op.datos, Q)
    N = 3**D
    vetos = {r%9:bytearray(N) for r in PADRES}
    perdida = Counter()
    crudo = Counter()
    filas = []
    for q in range(4, Q+1):
        formas, posterior = cuenta(q, D, L)
        frases = list(primeras(q, D))
        assert Counter(d for d,c in frases) == formas
        for r in PADRES:
            a = r % 9
            lista = grupos[a,q]
            D0 = vetos[a]
            for d, c in frases:
                m = 3**d
                inv = pow(2, -q, m)
                total = bytes([1]) * (N//m)
                for b in lista:
                    z = (c-b)*inv % m
                    D0[z::m] = total
            perdida[a] += len(lista)*posterior
            crudo[a] += F(len(lista)*81, 4**q)
            filas.append((q, r, len(lista), largos[q], len(frases), D0.count(1)))
    medidas = []
    for r in PADRES:
        a = r % 9
        tope = F(9*(a+1), 2**(Q+1))
        bruto = 1 - crudo[a] - tope
        presentes = vetos[a].count(1)
        sup = F(N-presentes, N)
        inf = sup - perdida[a] - tope
        assert 0 < bruto <= inf <= sup <= 1
        def piso(t):
            return int(t*10**12)
        medidas.append((r, a, presentes, N, piso(bruto), piso(inf), -((-sup*10**12)//1)))
        print(r, a, presentes, N, 'básica, inferior, superior', *medidas_texto(medidas[-1][4:]))
        (op.salida/f'vetos{a}').write_bytes(vetos[a])
    guardar(op.salida/'filas.csv', 'q padre candidatos maximo_reflejo palabras tritos_acumulados', filas)
    guardar(op.salida/'medidas.csv', 'padre a descartadas total basica12 inferior12 superior12', medidas)


def medidas_texto(vals):
    return (f'{Decimal(t)/10**12:.12f}' for t in vals)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for t in ['tritos','corte','pasos']:
        p.add_argument('--'+t, type=int, required=True)
    for t in ['datos','salida']:
        p.add_argument('--'+t, type=Path, required=True)
    if not __debug__:
        p.error('se requieren comprobaciones')
    evaluar(p.parse_args())
