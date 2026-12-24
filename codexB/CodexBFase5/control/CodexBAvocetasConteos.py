"""R675–695. Certificados enteros, columnas de la fila V y árboles con ambos signos.
No usa coma flotante. El cálculo directo de la reflexión itera T en enteros negativos.
"""
import argparse
from ast import literal_eval
from pathlib import Path
import re

CRUCES = Path(__file__).resolve().parents[1] / "cruces"


def exigir(verdad, datos):
    if not verdad:
        raise ValueError(datos)


def cotejar(modulo, nombre, lista):
    texto = (CRUCES / f"CodexBAvocetas{modulo}.lean").read_text(encoding="utf8")
    cuerpo = re.search(rf"(?ms)^def {nombre} : List ℕ :=\s*(\[.*?\])\s*\n\n", texto)
    exigir(cuerpo and literal_eval(cuerpo.group(1)) == lista, (modulo, nombre))


def avanzar(x, n):
    w = 0
    for _ in range(n):
        w += x % 2
        x = (3*x + 1) // 2 if x % 2 else x // 2
    return x, w


def menos(x, n):
    y, w = avanzar(-x, n)
    return -y, w


def hijos(y, signo):
    yield 2 * y
    impar, resto = divmod(2*y - signo, 3)
    if not resto:
        yield impar


def sucesores(anterior, signo):
    return {a for y in anterior for a in hijos(y, signo) if a % 3}


def semillas():
    """Dos inversiones impares y 35 pasos. Se toma el origen admisible más pequeño."""
    resultado = []
    for r in range(81):
        if not r % 3:
            resultado.append(0)
            continue
        posibles = []
        for c in range(1, 6):
            for a in range(1, 35 - c):
                z, resto = divmod((r << a) + 1, 3)
                if resto:
                    continue
                y, resto = divmod((z << (35 - c - a)) + 1, 3)
                origen = y << c
                if not resto and origen % 18 == 10:
                    posibles.append((origen - 10) // 18)
        j = min(posibles)
        exigir(j % 64 != 35 and menos(10 + 18*j, 35) == (r, 2), (r, j))
        resultado.append(j)
    return resultado


def pesos(modulo, seleccion, vueltas=400, altura=5000):
    """Construye los candidatos con enteros. La prueba se hace aparte en verifica."""
    a = [int(r % 3 != 0) for r in range(modulo)]
    for _ in range(vueltas):
        cambio = []
        for r in range(modulo):
            cambio.append(seleccion(sum(a[t % modulo] for t in hijos(r + j*modulo, -1))
                                    for j in range(3)))
        a = cambio
    mayor = max(a)
    return [(2*altura*v + mayor) // (2*mayor) for v in a]


def verifica(bajos, altos):
    for signo in (1, -1):
        for y in range(243):
            def valor(tabla, x):
                return tabla[(-signo*x) % 81]
            bajo = valor(bajos, y)
            alto = valor(altos, y)
            hijos_bajos = sum(valor(bajos, x) for x in hijos(y, signo))
            hijos_altos = sum(valor(altos, x) for x in hijos(y, signo))
            exigir(33*bajo <= 25*hijos_bajos and 25*hijos_altos <= 34*alto, (signo, y))
            if y % 3:
                exigir(1784 <= bajo <= 5000 and 1413 <= alto <= 5000, y)
            else:
                exigir(bajo == alto == 0, y)
    exigir((bajos[2], altos[1], altos[-1]) == (1784, 4514, 3076), "pesos de partida")


def nueva(d, j):
    y = 10 + 18*j
    z, w = menos(y, d + 1)
    return (z == 1 and not w % 2 and j % 64 != 35
            and (d < 2 or menos(y, d - 1)[0] != 1))


def envio(semilla, h, y):
    z, w = menos(y, h + 1)
    exigir(z == 1 and menos(y, h)[0] == 2, (h, y))
    ajustado = y if w % 2 else 2*y
    t, r = divmod(ajustado, 81)
    j = semilla[r] + (t << 34)
    vuelta = menos(10 + 18*j, 35)[0]
    original = vuelta if menos(vuelta, h + 1)[0] == 1 else menos(vuelta, 1)[0]
    exigir(nueva(h + 36, j) and original == y, (h, y, j))
    return j


def arboles(semilla, niveles):
    a, b, c = {1}, {1}, {2}
    print("n, unidades con T^n=1, con U^n=1, con U^n=2, nuevas distintas enviadas a n+36")
    for n in range(niveles + 1):
        traslado = {envio(semilla, n, y) for y in c}
        exigir(len(c) == len(traslado), n)
        exigir(1784 * 33**n <= 5000 * 25**n * len(c), n)
        for grupo, peso in ((a, 3076), (b, 4514)):
            exigir(1413 * 25**n * len(grupo) <= peso * 34**n, n)
        if n <= 5 or n % 4 == 0 or n == niveles:
            print(n, len(a), len(b), len(c), len(traslado))
        a, b, c = sucesores(a, 1), sucesores(b, -1), sucesores(c, -1)


def camino(x, h):
    tramo = [x]
    for _ in range(h):
        tramo.append(avanzar(tramo[-1], 1)[0])
    return tramo


def columnas(profundidad):
    """Compara la fila entera con los dos árboles y con los dos recorridos crudos."""
    izquierda, derecha = {1}, {1}
    print("d, columnas, extremo izquierdo, adicionales, nuevas, libres sin cita local (k=0,1)")
    for d in range(profundidad + 1):
        izquierda = sucesores(izquierda, 1)
        derecha = sucesores(derecha, -1)
        positivos, extras, raices = set(), set(), set()
        libres = [0, 0]
        ancho = 1 << d
        for i in range(ancho):
            j = ancho - 1 - i
            x, y = 8 + 18*i, 10 + 18*j
            z, w = avanzar(x, d + 1)
            t, u = menos(y, d + 1)
            exigir(z + t == 9 * 3**w and w == u, (d, i))
            if z == 1:
                positivos.add(i)
            if t == 1 and not w % 2:
                extras.add(j)
                if nueva(d, j):
                    raices.add(j)
                for r in (1, 2, 3, 4):
                    copia = x + 18*((ancho << r) - ancho)
                    salida, peso = avanzar(copia, d + r + 1)
                    exigir(salida + 1 == 9 * 3**peso and peso == w + r, (d, i, r))
            for k in range(2):
                diferencia = (18 * 3**k) << d
                a = camino(x + 2*diferencia, d + 5)
                b = camino(x + 3*diferencia, d + 5)
                exacta = a[-1] == b[-2]
                local = not set(a[-5:]).isdisjoint(b[-5:])
                libre = not set(a).isdisjoint(b)
                exigir(exacta == (z == 1 and (w+k) % 2 == 0), (d, i, k))
                exigir(local == (exacta or (k == 0 and j in extras)), (d, i, k))
                exigir(not local or libre, (d, i, k))
                libres[k] += libre and not local
        reales = {(y - 10)//18 for y in derecha if y % 18 == 10 and menos(y, d + 1)[1] % 2 == 0}
        exigir(positivos == {(x - 8)//18 for x in izquierda if x % 18 == 8}, d)
        exigir(extras == reales, d)
        exigir(25**d * (len(positivos) + len(extras)) <= 8 * 34**d, d)
        print(d, ancho, len(positivos), len(extras), len(raices), *libres)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--profundidad", type=int, default=13)
    p.add_argument("--arbol", type=int, default=28)
    p.add_argument("--familia", type=int, default=8)
    p.add_argument("--listas", action="store_true", help="imprime las tres listas reconstruidas")
    a = p.parse_args()
    if min(a.profundidad, a.arbol, a.familia) < 0:
        p.error("Los límites deben ser no negativos")
    semilla = semillas()
    bajos, altos = pesos(81, min), pesos(81, max)
    verifica(bajos, altos)
    for modulo, nombre, valores in [("TreintaYCinco", "semillas", semilla),
                                    ("PesosOchentaYUno", "bajos", bajos),
                                    ("PesosOchentaYUno", "altos", altos)]:
        if a.listas:
            print(nombre, valores)
        cotejar(modulo, nombre, valores)
    print("54 retornos, dos listas de 81 pesos y 243 restos por signo conformes")
    for n in range(a.familia + 1):
        d = 18 + 18*n
        j, resto = divmod((1 << (d-1)) - 14, 27)
        exigir(not resto and nueva(d, j), (d, j))
    print("Familia d=18+18n verificada hasta n", a.familia)
    columnas(a.profundidad)
    arboles(semilla, a.arbol)


if __name__ == "__main__":
    principal()
