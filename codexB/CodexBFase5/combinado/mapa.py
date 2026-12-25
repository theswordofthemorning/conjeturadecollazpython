"""Segundo ensayo. Primeros plazos en los 6800 y traslado con parámetro común.

Cada columna x+V(x)t parte del representante x del padre x. El reloj
individual h se detiene en la primera llegada a 1 para construir el mapa.
La comparación de los dos relojes permite continuar tras la llegada.
"""

import argparse
from collections import Counter, defaultdict, deque
import csv
import gzip
import json
from pathlib import Path


MODULO = 589824
TRITOS = 311
META = 3**TRITOS
SEPARADOR = 3**147
HORIZONTE = 167


def exigir(ok, detalle):
    if not ok:
        raise ValueError(detalle)


def caminata(x, tope):
    ruta = [x]
    for _ in range(tope):
        if x == 1:
            break
        x = x//2 if x%2 == 0 else (3*x+1)//2
        ruta.append(x)
    exigir(x == 1, ("límite sin alcanzar el uno", ruta[0], tope))
    return ruta


def mapa(padres, tope):
    rutas = {x: caminata(x, tope) for x in padres}
    alturas = {1: (0, 0)}
    for ruta in rutas.values():
        for z in reversed(ruta[:-1]):
            y = z//2 if z%2 == 0 else (3*z+1)//2
            h, p = alturas[y]
            exigir(alturas.setdefault(z, (h+1, p+z%2)) == (h+1, p+z%2), ("sufijo", z))
    paso = {z: (2**h)*(3**(TRITOS-p)) for z, (h, p) in alturas.items()}
    for z, V in paso.items():
        exigir(0 < z < SEPARADOR and V % SEPARADOR == 0 and z*META <= V, ("fila", z))
        if z != 1:
            y = z//2 if z%2 == 0 else (3*z+1)//2
            exigir(V%2 == 0 and 3**(z%2)*(V//2) == paso[y], ("arco", z))
    for x in padres:
        h, p = alturas[x]
        exigir(0 < h and HORIZONTE <= h+147 and paso[x] % MODULO == 0, ("padre", x))
    print("Visitas distintas", len(alturas), "máxima", max(alturas),
          "pesos hasta", max(p for h, p in alturas.values()))
    return rutas, paso, alturas


def socio(rutas):
    """Antes de insertar y, registrar los relojes alcanzables desde algún menor.

    Al encontrar z en un tiempo no mejor, el origen anterior domina el
    sufijo completo. La clave es (reloj de y, y). Basta llegar a 1 porque
    ya lo visitó el origen 1 en el instante cero.
    """
    mejor = {}
    for y in range(1, max(rutas)+1):
        if y in rutas:
            yield y, min((max(d, mejor[z][0]), d, *mejor[z], z)
                         for d, z in enumerate(rutas[y]) if z in mejor)
        k, z = 0, y
        while k <= HORIZONTE and (z not in mejor or k < mejor[z][0]):
            mejor[z] = k, y
            if z == 1:
                break
            z = z//2 if z%2 == 0 else (3*z+1)//2
            k += 1


def bosque(rutas, paso, horizonte=HORIZONTE):
    """Kruskal por tiempo de activación. La primera visita actúa como ancla.

    Cada unión retira un mínimo en cada uno de los dos órdenes. Se
    conservan las aristas para dar un camino testigo en el bosque.
    """
    padre = {r: r for r in rutas}
    menor = {r: r for r in rutas}
    umbral, por_paso, ancla = {}, {}, {}
    vecinos = defaultdict(list)

    def raiz(r):
        while padre[r] != r:
            padre[r] = padre[padre[r]]
            r = padre[r]
        return r

    def orden(x):
        return paso[x], x

    for h in range(horizonte+1):
        for r, ruta in rutas.items():
            if h >= len(ruta):
                continue
            z = ruta[h]
            y = ancla.setdefault(z, r)
            if r == y:
                continue
            a, b = sorted((raiz(r), raiz(y)))
            if a != b:
                c, d = sorted((menor[a], menor[b]), key=orden)
                padre[b] = a
                menor[a] = c
                umbral[b] = h
                por_paso[d] = h
                vecinos[r].append((h, y))
                vecinos[y].append((h, r))
    exigir(len(umbral) == len(rutas)-1 and umbral == por_paso, "cambio de un mínimo")
    exigir(min(rutas) == min(rutas, key=orden), "cambió el mínimo global")
    return umbral, vecinos


def camino(x, h, vecinos, paso):
    if h is None:
        return [x]
    cola = deque([x])
    origen = {x: None}
    while cola:
        v = cola.popleft()
        if v < x and paso[v] <= paso[x]:
            ruta = []
            while v is not None:
                ruta.append(v)
                v = origen[v]
            return ruta[::-1]
        for j, w in vecinos[v]:
            if j <= h and w not in origen:
                origen[w] = v
                cola.append(w)
    raise ValueError(("falta el testigo persistente", x, h))


def relojes(ruta, rutas, h):
    for x, y in zip(ruta, ruta[1:]):
        vistos = {z: k for k, z in enumerate(rutas[y][:h+1])}
        yield next((d, vistos[z], z) for d, z in enumerate(rutas[x][:h+1]) if z in vistos)


def bordes():
    # R1596. Coeficiente con las dos potencias de tres que rodean a 2^j.
    valores = [0]
    coef, alta = 1, 1
    for j in range(1, HORIZONTE+1):
        while alta < 2**j:
            alta *= 3
        coef = max(coef, (alta-1)//(alta-2**j), (2**j-1)//(2**j-alta//3))
        valores.append(coef*j//3)
    return valores


def rivales(x, ruta, h):
    """R1596 y la cota hasta. En el cuadrado sin cita sólo quedan y>=x.

    Para mejorar la pendiente en d,k hace falta y<=2^d T^d(x)/3^peso(d,x).
    Se comparan todas las pendientes restantes, incluido y=x.
    """
    cotas = []
    w = 0
    for d, z in enumerate(ruta[:h]):
        cotas.append((2**d*z//3**w, z, w))
        w += z%2
    exigir(len(cotas) == h and len({z for u, z, p in cotas}) == h, "repetición inicial")
    relojes = {z: (d, u, p) for d, (u, z, p) in enumerate(cotas)}
    techo = max(u for u, z, p in cotas)
    for y in range(x, techo+1):
        z, v = y, 0
        for k in range(h):
            if z in relojes:
                d, u, p = relojes[z]
                if y <= u:
                    exigir(2**k*3**p >= 2**d*3**v, ("mejora tardía", x, d, k, y))
            v += z%2
            z = z//2 if z%2 == 0 else (3*z+1)//2
    return techo


def pruebas(x, rutas, paso, alturas, directos, red, vecinos, borde):
    largo, impares = alturas[x]
    A = paso[x]
    yield 1, "altura", "exacto", dict(h=largo, peso=impares, incremento=str(A))
    h, d, k, y, z = directos[x]
    exigir(h <= HORIZONTE and h < largo, ("plazo directo", x))
    yield 2, "primero", "reunion", dict(h=h, d=d, k=k, y=y, z=z)
    p, w = 0, sum(m%2 for m in rutas[x][:d])
    v = y
    for _ in range(k):
        p += v%2
        v = v//2 if v%2 == 0 else (3*v+1)//2
    Y, resto = divmod(paso[z]*2**k, 3**p)
    exigir(v == z and resto == 0 and Y%2**k == 0 and 0 < Y <= A and 0 < y < x,
           ("igualdad identitaria", x))
    exigir(A%2**d == 0 and 3**w*(A//2**d) == paso[z], ("pendiente", x))
    yield 9, "traslado", "familia", dict(peso_x=w, peso_y=p, incremento_y=str(Y),
                                         incremento_z=str(paso[z]))
    if d <= 16:
        coste = max(0, p-w-2)
        vuelta = k+16-d
        impares16 = sum(r%2 for r in rutas[x][:16])
        pendiente = 2**vuelta*3**(2+coste+w-p)
        exigir(0 < pendiente <= MODULO*3**coste, ("paso a 16", x))
        nombre = "F4-76" if coste <= 12 else "F4-237" if coste <= 14 else "mas_tritos"
        yield 7, "paso16", nombre, dict(tritos=coste, k=vuelta, peso_x=impares16,
                                         peso_y=impares16+p-w, y=y, paso_y=str(pendiente))
    else:
        yield 7, "paso16", "posterior", dict(d=d)
    g = red.get(x)
    ruta = camino(x, g, vecinos, paso)
    citas = list(relojes(ruta, rutas, g))
    yield 12, "umbral", "minimo" if g is None else "cadena", dict(
        h=g, ruta=ruta, citas=citas)
    if g is None:
        caso = "sin_menor"
    elif g < h:
        caso = "adelanta"
    elif g == h:
        caso = "empata"
    else:
        caso = "retrasa"
    yield 13, "diferencia", caso, dict(directo=h, red=g, ventaja=h-g if g is not None else None)
    exigir(A%6**h == 0 and x+A > borde[h], ("período", x))
    techo = rivales(x, rutas[x], h) if x <= borde[h] else None
    yield 14, "periodo", "rival" if techo is not None else "borde", dict(
        h=h, borde=borde[h], hasta=techo, exponente_dos=largo, exponente_tres=TRITOS-impares)


def ensayo(raiz, tope, salida):
    archivo = raiz / "depuracion/zorro20261213/padres_tres_20261215.txt"
    padres = sorted(int(f.split()[0]) for f in archivo.read_text(encoding="utf-8").splitlines())
    archivo = raiz / "codexB/CodexBDieciseis/CodexBPendientes16.csv"
    with archivo.open(encoding="utf-8", newline="") as f:
        pendientes = {int(fila["padre"]) for fila in csv.DictReader(f)}
    exigir(len(set(padres)) == len(padres) == 6800 and len(pendientes) == 446, "población")
    rutas, paso, alturas = mapa(padres, tope)
    directos = dict(socio(rutas))
    red, vecinos = bosque(rutas, paso)
    borde = bordes()
    cuenta = Counter()
    primeras = {}
    maximos = {}
    with salida.open("xb") as f:
        with gzip.GzipFile(filename="", fileobj=f, mode="wb", compresslevel=6, mtime=0) as g:
            for x in padres:
                filas = list(pruebas(x, rutas, paso, alturas, directos, red, vecinos, borde))
                linea = [f"N{x}", x, "representante", filas]
                g.write((json.dumps(linea, separators=(",", ":"))+"\n").encode("utf-8"))
                for m, nombre, estado, datos in filas:
                    if m == 14:
                        cuenta[nombre, estado] += 1
                    if m != 13:
                        continue
                    for grupo in (("todos", "446") if x in pendientes else ("todos",)):
                        cuenta[grupo, estado] += 1
                        if estado == "adelanta":
                            primera = datos["red"], x, datos["directo"]
                            primeras[grupo] = min(primeras.get(grupo, primera), primera)
                            mayor = datos["ventaja"], x, datos["red"], datos["directo"]
                            maximos[grupo] = max(maximos.get(grupo, mayor), mayor)
    print("Plazos máximos", max(v[0] for v in directos.values()), max(red.values()))
    for clave in sorted(cuenta):
        print(*clave, cuenta[clave])
    print("Primeras", primeras)
    print("Mayores", maximos)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raiz", type=Path, required=True)
    p.add_argument("--tope", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    args = p.parse_args()
    ensayo(args.raiz, args.tope, args.salida)
