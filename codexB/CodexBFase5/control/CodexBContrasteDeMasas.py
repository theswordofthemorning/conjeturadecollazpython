"""R55. Segundo recuento por residuos de los sellos, incluidos los enlaces partidos.

Lee los 6800 restos y calcula las cuatro columnas antes de cargar la
implementación a contrastar. Usa sólo enteros y fracciones.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
import runpy

BASE = Path(__file__).resolve().parents[3]
LISTA = BASE / "depuracion/zorro20261213/padres_tres_20261215.txt"
R = tuple(int(f.split()[0]) for f in LISTA.read_text().splitlines())
K = (0, 1, 3, 6, 7)
M = 9 << 16
B = 1 << 14
Q3 = 3**9
T = [3**h for h in range(80)]
D = {0: 991, 1: 799, 3: 1279, 6: 1567, 7: 511}


def traza(x, n):
    p = 0
    for _ in range(n):
        if x % 2:
            x += (x+1)//2
            p += 1
        else:
            x //= 2
    return x, p


def sello(r):
    return (4096*(3*r+1)+D[r % 9])//27


def cilindros(datos):
    """Comprueba disjunción y normaliza en el sello dividido por 27."""
    dic = {}
    niveles = set()
    for h, a, r in sorted(datos):
        assert a % 27 == 11
        k = a//27 % T[h]
        niveles.add(h)
        assert all((m, k % T[m]) not in dic for m in niveles)
        dic[h, k] = r
    return dic


def proporciones(datos):
    return sum((Q(1, T[h]) for h, _ in datos), Q(0))


def prepara():
    largas = []
    cortas = defaultdict(list)
    emiten, pesos, pos = {}, {}, {}
    for r in R:
        z, p = traza(r, 16)
        pesos[r], pos[r] = p, z
        largas.append((p+7, 8192+6561*z, r))
        a, h = traza(r, 14)
        for i in K:
            if h >= 10 and (a-3*(i+9*((3-i) % 4))-1) % 108 == 0:
                assert r not in emiten and h == p-1
                emiten[r] = i
                cortas[i].append((h-1, 4096*a+D[i], r))
    return cilindros(largas), {i: cilindros(cortas[i]) for i in K}, emiten, pesos, pos


L, C, E, P, G = prepara()
assert len(L) == len(R) == 6800 and len(E) == 300
assert all(len({t % 65536 for t in R if t % 9 == i}) == 1360 for i in K)
assert {i: {s % 65536 for s in R if s % 9 == i} for i in K} == {
    i: {s % 65536 for s in R if s % 9 == 0} for i in K}


def subconjunto(i):
    """Mide las uniones sin decidir de antemano qué enlaces largos se abren."""
    union = dict(C[i])
    cruces = []
    for (h, a), t in L.items():
        comunes = [(m, c, C[i][m, c]) for m in range(9, 12)
                   if (m, c := a % T[m]) in C[i]]
        if not comunes:
            union[h, a] = t
            assert not (i in (1, 3, 7) and t in E)
            continue
        (m, c, s), = comunes
        # S_i(z)/27 avanza 2^14 * 3^m al crecer el índice de s en uno.
        base = (4096*traza(s, 14)[0]+D[i])//27
        assert base % T[m] == c
        j = (a-base)//T[m] * pow(B, -1, T[h-m]) % T[h-m]
        k = (sello(s) + (j << 28)) % T[h-m]
        cruces.append((s, t, h, h-m, k))
    return union, cruces


UC = {i: subconjunto(i) for i in K}
I = {i: proporciones(UC[i][0]) for i in K}


def interseccion(i, m, k):
    """Masa de las entradas en una subfamilia de sello k a m tritos."""
    u = UC[i][0]
    if any((h, k % T[h]) in u for h in range(9, m+1)):
        return Q(1, T[m])
    return sum((Q(1, T[h]) for h, y in u if h > m and y % T[m] == k), Q(0))


def competencia():
    f = Counter()
    compartidas = {}
    fracciones = defaultdict(list)
    for i in K:
        for s, t, h, m, k in UC[i][1]:
            u = Q(1, T[m])
            previa = interseccion(s % 9, m, k)
            partida = t in E and i in (1, 3, 7)
            if partida:
                assert previa == u and P[s] == 11
            elif i:
                assert previa == 0 and P[s] == 11 and i in (1, 3, 7)
            else:
                assert P[s] > 11 and P[t] > 11
            f[s] += u-previa
            compartidas[i, t] = s
            fracciones[s].append((m, k))
    for s, trozos in fracciones.items():
        cilindros((m, 27*k+11, s) for m, k in trozos)
    return f, compartidas


J, COMUNES = competencia()


def excesos():
    """Masa mala por primera infracción. Se conservan las dos lecturas
    de los enlaces divididos y se resta su intersección exacta.
    """
    mal = []
    for n in range(5):
        def falla(r, d):
            if n < d or P[r] > 11:
                return Q(1)
            return mal[n-d][r % 9]

        fila = {}
        for i in K:
            z = sum(falla(s, 1)/T[m] for (m, _), s in C[i].items())
            for (h, _), t in L.items():
                q = falla(t, 2)
                z += q/T[h]
                if (i, t) in COMUNES:
                    if (t in E and i in (1, 3, 7)) or i == 0 or n == 0:
                        z -= q/T[h]
            assert 0 <= z <= 1
            fila[i] = z
        mal.append(fila)
    assert mal[0] == I
    return mal


MAL = excesos()


def opuestos():
    """Proyección a los tritos de a de la ecuación 4G(w)=c*a+d."""
    total = Counter()
    destinos = {r: (c, d) for r in R for h, c, d in
                ((5147, 27, 35), (28415, 81, 77), (31847, 27, 31)) if r % 65536 == h}
    cortos = set()
    filas = defaultdict(list)
    for a, (c, d) in destinos.items():
        for t in R:
            y, resto = divmod(4*G[t]-d-c*a, 9*c)
            if resto:
                continue
            m = P[t]+2-(3 if c == 27 else 4)-2
            k = y*pow(1 << 16, -1, T[m]) % T[m]
            g = (sello(a)+(k << 28)) % T[m]
            filas[a].append((m, 27*g+11, t))
            assert interseccion(a % 9, m, g) == 0
            assert 8 <= m <= 11 and a not in E and P[a] >= 13
            z = Q(1)
            if m == 8:
                cortos.add(t)
                z = MAL[4][t % 9]
            total[a] += Q(1360, T[m]*B**2)*z
    for entradas in filas.values():
        cilindros(entradas)
    assert len(total) == 13 and len(cortos) == 370 and not (cortos & set(E))
    assert all(len({r for r in cortos if r % 9 == i}) == 74 for i in K)
    return total, cortos


A, FIN = opuestos()


def por_clase():
    """Reducción a la recurrencia de dos términos observada al agregar por clase."""
    simples = Counter()
    dobles = Counter()
    for i in K:
        for j in K:
            origen = [r for r in R if r % 9 == i and P[r] == 11]
            simples[i, j] = sum(E.get(r) == j for r in origen)
            dobles[i, j] = sum((j, r) not in COMUNES or r not in E or j not in (1, 3, 7)
                               for r in origen)
        assert [simples[i, j] for j in K] == [6, 1, 18, 0, 18]
        assert [dobles[i, j] for j in K] == [525, 482, 482, 525, 482]
    n = [74, 43*74]
    for _ in range(3):
        n.append(43*n[-1]+2496*n[-2])
    return n


N = por_clase()


def cuenta(r):
    """La primera pieza lleva el resto de la palabra a una clase completa."""
    entradas = I[r % 9]
    termina = Q(1360, B**3) if r in FIN else Q(0)
    s = l = Q(0)
    if P[r] == 11:
        if r in E:
            s = sum(Q(1360*N[n-1], B**(n+3)) for n in range(1, 5))
        opciones = 2 if r in E else 5
        l = sum(Q(opciones*1360*N[n-2], B**(n+3)) for n in range(2, 5))
    return entradas, (1-entradas)*(termina+s+l), J[r]*(Q(1360, B)-s), A[r]


def main():
    if not __debug__:
        raise ValueError("Se requieren las comprobaciones de Python")
    filas = {r: cuenta(r) for r in R}
    original = runpy.run_path(str(Path(__file__).with_name("CodexBMasasDePatrones.py")))
    assert original["PADRES"] == R
    for r in R:
        assert filas[r] == original["cuenta"](r), r
    for n in range(5):
        for i in K:
            assert MAL[n][i]+original["libre"](i, n) == 1
            assert sum(original["N"][n][s] for s in R if s % 9 == i) == N[n]
    print("Coinciden las cuatro contribuciones en los", len(filas), "padres")
    print("Entradas de 28, incluidas las que admiten dos de 14", len(L))
    print("Clase, entradas cortas, intersecciones completas, exceso a cuatro unidades")
    for i in K:
        print(i, len(C[i]), len(UC[i][1]), MAL[4][i])
    print("Prefijos de peso once por clase de origen", *N)
    print("Coinciden los 25 excesos y las 25 cuentas de prefijos")
    print("Proporción final", sum(sum(f) for f in filas.values())/6800)


if __name__ == "__main__":
    main()
