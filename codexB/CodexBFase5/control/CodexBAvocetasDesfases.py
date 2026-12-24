"""R700–749. Encuentros, tablas finitas y conteos de excepciones por desfase.

El cálculo de la tabla usa el cociente del extremo de partida. La verificación
directa recorre órbitas y la de los conteos usa la recurrencia por el último paso.
"""
import argparse
from functools import lru_cache
from math import comb


def exigir(condicion, caso):
    if not condicion:
        raise ValueError(caso)


def paso(x):
    return (3*x+1) >> 1 if x & 1 else x >> 1


def tramo(x, n):
    w = 0
    for _ in range(n):
        w += x & 1
        x = paso(x)
    return x, w


def orbita(x, n):
    a = [x]
    for _ in range(n):
        a.append(paso(a[-1]))
    return a


def verifica_relojes(hasta):
    print("d columnas con cita libre / local / sólo temprana, mayor k mínimo")
    for d in range(hasta+1):
        libres, locales = set(), set()
        mayor = -1
        for i in range(1 << d):
            x = 8+18*i
            minimo = None
            for k in range(d+10):
                u = (18 << d)*3**k
                a = orbita(x+2*u, d+5)
                b = orbita(x+3*u, d+5)
                comun = bool(set(a).intersection(b))
                local = bool(set(a[d+1:]).intersection(b[d+1:]))
                exigir(comun == (a[-1] in b or b[-1] in a), (d, i, k))
                if comun:
                    if minimo is None:
                        minimo = k
                    exigir(minimo < d+7 and (k < d+7 or local), (d, i, k))
                    libres.add(i)
                    mayor = max(mayor, minimo)
                if local:
                    locales.add(i)
                for c, e in ((a, b), (b, a)):
                    if c[-1] in e[:d+1]:
                        for j in range(d+1):
                            if e[j] == c[-1]:
                                n = d+5-j
                                exigir(k <= n+1, (d, i, k, n))
                                exigir(1 << n <= 3**(tramo(c[j], n)[1]+1), (d, i, k))
        exigir(16**d*len(libres) <= 2048*(d+8)*31**d, d)
        print(d, len(libres), len(locales), len(libres-locales), mayor)


def candidato(r, z, potencia, p, q, ancho, escala, margen):
    # X = ancho*l+r, T^n X = potencia*l+z.
    coeficiente = potencia-ancho
    l, residuo = divmod(escala*(q-p)+r-z, coeficiente)
    if residuo:
        return None
    y = ancho*l+r-escala*p
    if margen < y and y+margen < escala and y%3:
        return y
    return None


def comprueba(r, n, p, q, escala, margen, y):
    exigir(margen < y and y+margen < escala and y%3, (n, r, p, q))
    exigir((y+escala*p)%(1 << n) == r, (n, r, p, q))
    exigir(tramo(y+escala*p, n)[0] == y+escala*q, (n, r, p, q))


def tabla(n, p, q, margen, bajos=True, literal=False):
    """Si literal se recorren los |D| estados para cada palabra, sin poda."""
    c = 18 << (n-5)
    ancho = 1 << n
    b = n+(ancho+margen).bit_length()
    u = 3**b
    primeros = []
    alto = None
    for r in range(ancho):
        z, a = tramo(r, n)
        s = 3**a
        d = s-ancho
        if bajos:
            escala = c
            for w in range(b):
                y = candidato(r, z, s, p, q, ancho, escala, margen)
                if y is not None:
                    comprueba(r, n, p, q, escala, margen, y)
                    primeros.append((w, y))
                escala *= 3
        pendiente = ancho*q-s*p
        if not literal and (alto or d*pendiente < 0 or d*(d-pendiente) < 0):
            continue
        m = abs(d)
        inicial = estado = u%m
        for k in range(m):
            v = u+(m-u%m)+estado
            if literal:
                # Segunda fórmula. Se comprueba el entero truncado, como en R724.
                y = max(0, (c*pendiente*v-(ancho*z-s*r))//d)
                vale = (y%3 and margen < y and y+margen < c*v
                        and (y+c*v*p)%ancho == r and tramo(y+c*v*p, n)[0] == y+c*v*q)
            else:
                vale = candidato(r, z, s, p, q, ancho, c*v, margen) is not None
            if vale:
                if alto is None:
                    w = b+k
                    escala = c*3**w
                    y = candidato(r, z, s, p, q, ancho, escala, margen)
                    exigir(y is not None, (n, p, q, r, w))
                    comprueba(r, n, p, q, escala, margen, y)
                    alto = (r, a, w)
                if not literal:
                    break
            estado = 3*estado%m
            if not literal and estado == inicial:
                break
        if alto and not bajos and not literal:
            break
    return alto, sorted(primeros)


def mascara(alto, datos):
    return "".join("1" if alto or any(w or (y << j)%9 == 8 for w, y in datos)
                   else "0" for j in range(6))


def alturas(hasta):
    print("Desfase n, prefijos p q, primer (resto, impares del tramo, peso previo) o vacío")
    for n in range(5, hasta+1):
        for p, q in ((2, 3), (3, 2)):
            margen = 2 << (n-5)
            alto, _ = tabla(n, p, q, margen, bajos=False)
            if n <= 7:
                exigir(tabla(n, p, q, margen, False, True)[0] == alto, (n, p, q))
            print(n, p, q, alto or "-")
            if alto:
                realiza(n, p, q, margen, alto)
    for n, p, q, j, i in ((9, 2, 3, 4, 91), (10, 3, 2, 6, 966)):
        d = j+n-5
        x = 8+18*i
        y, w = tramo(x, j)
        c = (18 << (n-5))*3**w
        exigir(tramo(x+(18 << d)*p, d+5)[0] == tramo(x+(18 << d)*q, j)[0], (n, i))
        exigir((2 << (n-5)) < min(y, c-y), (n, i))
        exigir((w, y) in tabla(n, p, q, 2 << (n-5))[1], (n, i))
        print("Semilla", n, "d i j w y", d, i, j, w, y)

def realiza(n, p, q, margen, alto):
    """Construye un origen real. Se ensaya cada posición del único impar del bloque."""
    r, a, w = alto
    g = n-5
    c = (18 << g)*3**w
    y = candidato(r, tramo(r, n)[0], 3**a, p, q, 1 << n, c, margen)
    x = y
    for _ in range(w-1):
        for t in range(4):
            z, resto = divmod((x << 4)-(1 << t), 3)
            if not resto and z%3:
                x = z
                break
        else:
            raise ValueError(("inversa", n, w))
    for t in range(1, 19):
        v, resto = divmod((x << 19)-(1 << t), 3)
        if not resto and v%18 == 8:
            break
    else:
        raise ValueError(("V", n, w))
    j = 4*w+15
    d = j+g
    i = (v-8)//18
    exigir(0 < i < 1 << d and tramo(v, j) == (y, w), (n, w))
    exigir(tramo(v+(18*p << d), d+5)[0] == tramo(v+(18*q << d), j)[0], (n, w))
    exigir(margen < min(y, c-y), (n, w))
    print("  Entrada reconstruida en d", d, "bits del índice", i.bit_length())


def directo(j, n, p, q, margen):
    g = n-5
    d = j+g
    entradas = []
    for i in range(1 << d):
        v = 8+18*i
        if tramo(v+(18*p << d), d+5)[0] == tramo(v+(18*q << d), j)[0]:
            y, w = tramo(v, j)
            if margen < min(y, (18 << g)*3**w-y):
                entradas.append((w, y))
    return entradas


def ejemplos(hasta):
    casos = [(5, 13, 11, 0), (5, 14, 37, 0), (5, 2, 3, 0), (5, 0, 1, 0),
             (5, 13, 11, 1), (5, 14, 37, 1), (6, 14, 18, 0), (7, 68, 130, 0)]
    for n, p, q, margen in casos:
        alto, datos = tabla(n, p, q, margen)
        exigir((alto, datos) == tabla(n, p, q, margen, literal=True), (n, p, q))
        fases = mascara(alto, datos)
        conteos = []
        for j in range(hasta+1):
            entradas = directo(j, n, p, q, margen)
            exigir(not entradas or fases[j%6] == "1", (n, j, p, q))
            if not alto:
                exigir(set(entradas).issubset(datos), (p, q, j))
                if j:
                    predicho = sum(cuenta(j-1, w, y) for w, y in datos)
                    exigir(predicho == len(entradas), (n, p, q, j))
            conteos.append(len(entradas))
        print("n p q M", n, p, q, margen, "alto", alto, "bajos", datos,
              "fases", fases, "conteos j desde 0", *conteos)


@lru_cache(maxsize=None)
def cuenta(j, w, y):
    if not j:
        return int(w == 0 and y%9 == 4)
    a = cuenta(j-1, w, 2*y)
    if w and y%3 == 2:
        a += cuenta(j-1, w-1, (2*y-1)//3)
    return a


def verifica_fases(w):
    """Para todas las unidades se compara la interpolación con dos vueltas extra."""
    periodo = 6*3**w
    modulo = 9*3**w
    filas = [[int(a == 4) for a in range(9)]]+[[0]*(9*3**k) for k in range(1, w+1)]
    historia = []
    for j in range((w+3)*periodo):
        historia.append(filas[w])
        siguientes = []
        for k, fila in enumerate(filas):
            f = [fila[(2*y)%len(fila)] for y in range(len(fila))]
            if k:
                for y in range(2, len(fila), 3):
                    f[y] += filas[k-1][((2*y-1)//3)%len(filas[k-1])]
            siguientes.append(f)
        filas = siguientes
    for y in range(modulo):
        for r in range(periodo):
            datos = [historia[r+i*periodo][y] for i in range(w+3)]
            if not y%3:
                exigir(not any(datos), (w, y, r))
            diferencias = datos[:w+1]
            coeficientes = []
            while diferencias:
                coeficientes.append(diferencias[0])
                diferencias = [b-a for a, b in zip(diferencias, diferencias[1:])]
            exigir(min(coeficientes) >= 0, (w, y, r))
            if w and y%3:
                exigir(coeficientes[-1] == periodo**(w-1), (w, y, r))
            for t in (w+1, w+2):
                exigir(sum(a*comb(t, k) for k, a in enumerate(coeficientes)) == datos[t], (w, y, r, t))
    print("Peso", w, "período", periodo, "destinos", modulo, "dos vueltas extra correctas")
    if w == 1:
        print("Cuenta (14,37) en fechas 1 a 36", *(historia[j][53%27] for j in range(36)))


def principal():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--desfase", type=int, default=18)
    argumentos.add_argument("--profundidad", type=int, default=11)
    argumentos.add_argument("--directo", type=int, default=11)
    argumentos.add_argument("--peso", type=int, default=3)
    a = argumentos.parse_args()
    exigir(a.desfase >= 5 and min(a.profundidad, a.directo, a.peso) >= 0, a)
    print(a)
    verifica_relojes(a.profundidad)
    alturas(a.desfase)
    ejemplos(a.directo)
    for w in range(a.peso+1):
        verifica_fases(w)
    print("OK")


if __name__ == "__main__":
    principal()
