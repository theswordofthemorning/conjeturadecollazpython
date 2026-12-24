"""Avocetas. Comprobaciones por preimágenes de los dos plazos y de R1569–1570."""

import argparse
import csv
from pathlib import Path


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def paso(n):
    return (3*n+1)//2 if n%2 else n//2


def itera(n, k):
    for _ in range(k):
        n = paso(n)
    return n


def primero(y, n, k, maximos):
    """Busca hasta k inclusive. Un resultado vacío sólo descarta esas fechas."""
    fila = [y]
    for j in range(k+1):
        cota = maximos[k-j]
        nueva = []
        for v in fila:
            if v < n:
                exige(0 < v and itera(v, j) == y, v, j, y)
                return j
            # T^r(x)+1 <= (3/2)^r (x+1). Las preimágenes de un múltiplo
            # de tres sólo duplican. El primer paso procede de un par
            # o de un impar según la rama inversa elegida.
            if v > cota or v%3 == 0:
                continue
            nueva.append(2*v)
            if v%3 == 2:
                nueva.append((2*v-1)//3)
        fila = nueva
        if not fila:
            break
    return None


def cuadro(n, d, k):
    """Esquinas del rectángulo [0,d] por [0,k], con n>1."""
    exige(n > 1 and d >= 0 and k >= 0, n, d, k)
    maximos = [(3**i*n >> i)-1 for i in range(k+1)]
    y = n
    lista = []
    for i in range(d+1):
        j = primero(y, n, k, maximos)
        if j is not None:
            lista.append((i, j))
            if j == 0:
                break
            k = j-1
        y = paso(y)
    return tuple(lista)


def verifica_pequenos(limite, reloj):
    # Contraste por iteración directa de los menores, sin invertir ramas.
    llegadas = {}
    for n in range(1, limite+1):
        camino = [n]
        for _ in range(reloj):
            camino.append(paso(camino[-1]))
        if n > 1:
            pares = [(i, llegadas[y]) for i, y in enumerate(camino) if y in llegadas]
            t = tuple((i, j) for i, j in pares if all(
                a >= i or b > j for a, b in pares))
            exige(t == cuadro(n, reloj, reloj), n, t)
        for j, y in enumerate(camino):
            llegadas[y] = min(llegadas.get(y, j), j)


def texto(pares):
    return " ".join(f"{i}/{j}" for i, j in pares)


def anclas(n, pares):
    return bool(pares) and pares[-1][1] == 0 and (
        pares[0][0] == 0 or (n%3 == 0 and pares[0][0] == 1))


def lee(fuente):
    with fuente.open(encoding="ascii", newline="") as f:
        for fila in csv.DictReader(f):
            n = int(fila["primero"])
            pares = tuple(tuple(map(int, par.split("/"))) for par in fila["pares"].split())
            exige(len(pares) == 6 and fila["cantidad"] == "1", n, pares)
            exige(pares[-1][1] == 0 and pares[0][1] > 0, pares)
            yield n, pares


def candidatos(n, h, k):
    # Se buscan sólo candidatos suficientes. La prueba de éxito consiste
    # en volver a invertir todas las ramas pertinentes desde cada destino.
    for r in range(1 << k):
        y = r
        w = 0
        for _ in range(k):
            w += y%2
            y = paso(y)
        if w < 2 or 2*3**(w-1) <= 1 << k or (2*y-1)%9:
            continue
        modulo = 3**(w-1)
        a = (2*y-1)//3
        t = (a-n)*pow(1 << h, -1, modulo) % modulo
        yield n+6**h+(t << h)


def estudia(n, pares):
    d, k = pares[-1][0], pares[0][1]
    h = max(1, d, k)
    periodo = 6**h
    exige(cuadro(n, d, k) == pares, n, pares)
    if pares[0][0] > 1:
        return "imposible", 0, 0
    if anclas(n, pares) and cuadro(n+periodo, d, k) == pares:
        base = n
        clase = "desde_el_origen"
    else:
        exige(pares[0][0] == 1 and n%3 != 0, n)
        for base in candidatos(n, h, k):
            if anclas(base, pares) and cuadro(base, d, k) == pares:
                break
        else:
            raise ValueError(f"Sin decisión sobre la lista de {n}")
        clase = "desde_otra_base"
    # Los extremos permiten truncar en d y k por separado, aunque H sea mayor.
    for q in (0, 1, 2, 31):
        x = base+q*periodo
        exige(anclas(x, pares) and cuadro(x, d, k) == pares, n, q)
    return clase, base, periodo


def certifica(fuente, salida):
    datos = []
    for n, pares in lee(fuente):
        clase, base, periodo = estudia(n, pares)
        datos.append((n, n%3, clase, base, periodo, texto(pares)))
    exige(len(datos) == 8 and len({f[0] for f in datos}) == 8)
    with salida.open("w", encoding="ascii", newline="") as f:
        escribe = csv.writer(f, lineterminator="\n").writerow
        escribe(("origen", "resto3", "tipo", "base", "paso", "esquinas"))
        for dato in datos:
            escribe(dato)


def construccion(cantidad, reloj):
    # Perfil concreto de R1552. Se comprueba la desigualdad más ajustada
    # con enteros y se calcula la intersección de las dos progresiones.
    r, k, e = 96, 4, 57
    lista = ((150, 4), (152, 1), (153, 0))
    for d, j in lista:
        t = d-r
        exige((2**t-1)%3**j == 0 and 2**j*3**r < 3**j*2**(r+t) < 2**(j+1)*3**r)
    b = pow(3**r, -1, 2**e)
    b += 2**e*((pow(2**r, -1, 3**k)-b)*pow(2**e, -1, 3**k) % 3**k)
    incremento = 2**e * 3**k
    b += incremento
    exige(b > 2**(k+e))
    for q in range(cantidad):
        factor = b+q*incremento
        n = (factor << r)-1
        cima = itera(n, r)
        exige(n%3**k == 0 and cima == 3**r*factor-1 and cima%2**e == 0)
        t = cuadro(n, r+e, reloj)
        exige(t == lista, n, t)
    print(f"b = {b} + {incremento} q")
    print(f"n = {(b << r)-1} + {incremento << r} q")
    print(f"q de 0 a {cantidad-1}, rectángulo {r+e} por {reloj}, pares {texto(lista)}")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seis", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    p.add_argument("--cantidad", type=int, required=True)
    p.add_argument("--reloj", type=int, required=True)
    p.add_argument("--control", type=int, required=True)
    a = p.parse_args()
    exige(a.cantidad > 0 and a.reloj >= 4 and a.control >= 2)
    exige(a.salida.resolve() != a.seis.resolve())
    verifica_pequenos(a.control, a.reloj)
    print(f"Contraste de 2 a {a.control}, lado {a.reloj}")
    construccion(a.cantidad, a.reloj)
    certifica(a.seis, a.salida)


if __name__ == "__main__":
    principal()
