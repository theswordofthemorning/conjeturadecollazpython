"""Recuento exacto independiente de R27, R32 y R33. Sólo lectura.

Se recorren todas las preimágenes al largo más corto de peso w+2 sin
usar el valor de c de los certificados de Lean o de las tablas de Astra.
El cotejo histórico se hace al final. No se suma cobertura.
"""
from collections import Counter
from csv import reader
from pathlib import Path

BASE = Path(__file__).resolve().parents[3] / "depuracion"
FASE4 = BASE / "fase4_20261218/evidencia"
ZORRO = BASE / "zorro20261213"
IMPAR = ZORRO / "victus3_20261218/evidencia"
M = 589824


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def filas(ruta):
    with ruta.open(encoding="utf-8-sig", newline="") as archivo:
        tabla = reader(archivo)
        next(tabla)
        for fila in tabla:
            yield tuple(map(int, fila))


def paso(x, d):
    w = 0
    for _ in range(d):
        if x % 2:
            x = 3*x + 1
            w += 1
        x //= 2
    return x, w


def inversas(z, d, p):
    if p > d or p < 0:
        return
    if not p:
        yield z << d
        return
    if z % 3 == 0:
        return
    if p < d:
        yield from inversas(2*z, d-1, p)
    if z % 3 == 2:
        yield from inversas((2*z-1)//3, d-1, p-1)


def cortas(z, p):
    if z % 3 == 0:
        return None, []
    # Entre las dos primeras inversas impares posibles, con a lo sumo
    # cuatro divisiones, siempre hay una cuyo origen es unidad módulo 3.
    for d in range(p, 4*p+1):
        us = sorted(inversas(z, d, p))
        if us:
            return d, us
    raise ValueError((z, p))


def fechas(archivo, funcion):
    res = {}
    for r, i, j, *campos in filas(archivo):
        for k in range(i, j+1):
            exige((r, k) not in res, r, k)
            res[r, k] = funcion(*campos)
    return res


def altura(y):
    n = y+1
    q = 0
    while n % 3 == 0:
        n //= 3
        q += 1
    return q


def tramos(padres):
    origenes = {}
    empates = {}
    por_padre = {}
    por_fecha = Counter()
    por_cuota = Counter()
    por_b = Counter()
    por_nivel = Counter()
    por_fecha_cuatro = Counter()
    por_altura = Counter()
    testigos = {}
    for r in padres:
        for j in range(17):
            z, w = paso(r, j)
            d, us = cortas(z, w+2)
            if not us:
                exige(j == 0 and r % 3 == 0, r, j)
                por_fecha[j, 0] += 1
                continue
            c = d-j-2
            exige(2 <= c <= 5, r, j, d)
            q = next(i for i in range(8) if 2**(c+2+i) < 3**(2+i))
            h = 3**q
            g = 2**(18+c)
            t_y = []
            formas = []
            for u in us:
                b = 9*u - 2**(2+c)*r
                exige(-15 <= b <= 63 and u % 2 == 1, r, j, b, u)
                s = (-(u+1)*pow(g, -1, h)) % h
                x = r+M*s
                v = u+g*s
                exige((v+1) % h == 0, r, j, u, s)
                y = 2**q*((v+1)//h)-1
                t_y.append((s, y))
                formas.append(b)
                sitio, peso = paso(x, j)
                exige(0 < y < x and paso(y, d+q) == (sitio, peso+q+2), x, y, j)
                exige(paso(y, q) == (v, q), r, j, q)
                # Se compara también el siguiente término de las dos rectas.
                dx, dy = M*h, 2**(18+c+q)
                dest, w1 = paso(x+dx, j)
                exige(dy < dx and paso(y+dy, d+q) == (dest, w1+q+2), x, y)
                por_b[c, b] += 1
                if j == 16:
                    por_altura[c, altura(y)] += 1
                    if c == 2:
                        primero = next(i for i in range(17) if paso(y, i+6)[0] == paso(x, i)[0])
                        por_fecha_cuatro[primero] += 1
                        fecha = {-7: 0, 3: ((x+1) & -(x+1)).bit_length()+1,
                                 -9: 15 if r == 51327 else 16}[b]
                        exige(primero == fecha, x, y, primero, fecha)
                        a = {-7: 73, 3: 33, -9: 81}[b]
                        exige(81*y+a == 64*x, r, s, b)
            exige(len({s for s, _ in t_y}) == len(us) <= 2, r, j, us)
            por_fecha[j, len(us)] += 1
            por_cuota[j, c] += 1
            if j:
                origenes[r, j] = (c, q+2, h, tuple(sorted(t_y)))
                if len(us) == 2:
                    empates[r, j] = (c, q+2, tuple(formas), tuple(sorted(s for s, _ in t_y)))
            if j == 16:
                por_padre[r] = q, len(us)
                por_nivel[q, len(us)] += 1
                if r in (91, 10843, 51327, 125055):
                    testigos[r] = (c, q, tuple(sorted(t_y)))

    tramos_previos = fechas(IMPAR/"tramos_impar.csv",
        lambda c, d, h, s, t, y, z: (c, d, h, tuple(sorted({(s, y), (t, z)}))))
    empates_previos = fechas(IMPAR/"empates_impar.csv",
        lambda c, d, f, g, s, t: (c, d, tuple(sorted((f, g))), tuple(sorted((s, t)))))
    exige(origenes == tramos_previos, "No coinciden los tramos de adelanto impar")
    exige(empates == empates_previos, "No coinciden los empates de adelanto impar")
    primero_f4 = {}
    for r, *serie in filas(FASE4/"76.csv"):
        exige(r not in primero_f4, r)
        primero_f4[r] = next((h, n) for h, n in enumerate(serie) if n)
    exige(por_padre == primero_f4, "No coinciden los primeros niveles de F4-76")

    print("Cruce con adelanto impar, fechas 1 a 16:", len(origenes), "coincidencias")
    print("Pares (padre,fecha) con dos restos:", len(empates), "en",
          len({r for r, j in empates}), "padres")
    print("Fecha 0, sin origen y con un origen:", por_fecha[0, 0], por_fecha[0, 1])
    print("Fecha 16, padres por c=2,3,4,5:", *(por_cuota[16, c] for c in range(2, 6)))
    print("F4-76, coincidencias en nivel inicial y número de restos:", len(por_padre))
    print("(tritos,restos) y padres:", sorted(por_nivel.items()))
    print("(c,b) y ocasiones en 0 a 16:", sorted(por_b.items()))
    print("Primer encuentro c=2 por fecha, tomando los restos de j=16:", sorted(por_fecha_cuatro.items()))
    print("Alturas en los representantes mínimos de t a j=16, (c,q extra):", sorted(por_altura.items()))
    for r, (c, q, candidatos) in sorted(testigos.items()):
        print("Padre", r, "c", c, "tritos", q, "(t,z)", candidatos)


def un_bit_y_seis_subfamilias(padres):
    pendientes = {f[0] for f in filas(FASE4/"recibo16/pendientes.csv")}
    exige(len(pendientes) == 446 and pendientes <= set(padres), len(pendientes))
    claves = {paso(r, 16): r for r in padres}
    exige(len(claves) == len(padres), "Colisión de padres")
    pares = []
    for r in padres:
        for s in range(2):
            x = r+M*s
            y = claves.get(paso(x, 17))
            if y is None:
                continue
            exige(x == 2*y+1 and r in pendientes and y in pendientes, x, y)
            a = (x+1)//2**15
            exige((x+1) % 2**15 == 0 and paso(x, 17) == ((3**15*a-1)//4, 15), r, s)
            pares.append((x, y))
    print("Parejas de un bit a cero, a fechas 17 y 16 con igual peso:", sorted(pares))
    datos = [(94959, 0, 49, 0, 84), (192511, 0, 31, 12, 54),
             (180223, 1, 33, 12, 56), (360447, 2, 34, 12, 57),
             (378651, 4, 38, 10, 63), (453871, 4, 0, 34, 1)]
    for r, s, k, h, D in datos:
        x, m = r+M*s, M*2**k*3**h
        z, w = paso(x, 16+k)
        exige(r in padres and (z, w+h+2) == (22812392, 48), r)
        y, b = x, m
        for _ in range(D):
            exige(b % 2 == 0, r, y, b)
            y, b = (3*y+1, 3*b) if y % 2 else (y//2, b//2)
            exige(y > x and b >= m, r, y, b)
        exige((y, b) == (8439502, M*3**35), r, y, b)
    print("Seis subfamilias, padres que figuraban en el recibo 16:",
          [d[0] for d in datos if d[0] in pendientes])


def main():
    padres = [int(linea.split()[0]) for linea in
              (ZORRO/"padres_tres_20261215.txt").read_text(encoding="utf8").splitlines()]
    exige(len(padres) == 6800 and sorted(set(padres)) == padres and max(padres) < M, "Padres")
    un_bit_y_seis_subfamilias(padres)
    tramos(padres)


if __name__ == "__main__":
    main()
