"""Contraste de ambos lotes sin importar los generadores.

Propagación hacia delante de todos los posibles menores, componentes
con aristas consecutivas, evaluación afín y controles de los quince
métodos. Se rechaza cualquier discrepancia, incluso con python -O.
"""

import argparse
from collections import defaultdict
import csv
import gzip
import json
from pathlib import Path

MODULO = 589824
TRITOS = 311
TOP = 167


def igual(a, b, nota):
    if a != b:
        raise ValueError((nota, a, b))


def traza(n, h, signo=1):
    valores, pesos = [n], [0]
    for _ in range(h):
        if n & 1:
            n = (3*n+signo) >> 1
            pesos.append(pesos[-1]+1)
        else:
            n >>= 1
            pesos.append(pesos[-1])
        valores.append(n)
    return valores, pesos


def numero(v):
    if isinstance(v, str):
        n = int(v)
        igual(str(n), v, "decimal")
        igual(abs(n) >= 2**63, True, "entero pequeño codificado como texto")
        return n
    return v


def leer(ruta):
    with gzip.open(ruta, "rt", encoding="utf-8") as f:
        for linea in f:
            caso, n, tipo, filas = json.loads(linea)
            igual((caso, tipo), (caso[0]+str(n), {"P": "padre", "N": "representante"}[caso[0]]), caso)
            datos = {(m, nombre): (v, obj) for m, nombre, v, obj in filas}
            igual(len(datos), len(filas), ("prueba duplicada", caso))
            yield caso, n, datos


def adelante(maximo, objetivos, signo, H):
    """Capa k de T^k(y). En una misma visita basta el menor y.

    Si un tiempo anterior ya aportó un origen igual o menor para z,
    todo el futuro de la entrada nueva está dominado. Se guarda por
    destino la frontera de pares (k,y), con y estrictamente decreciente.
    """
    frontera = defaultdict(list)
    previos = {}
    capa = {n: n for n in range(1, maximo)}
    for k in range(H+1):
        siguiente = {}
        for z, y in capa.items():
            if previos.get(z, maximo) <= y:
                continue
            previos[z] = y
            if z in objetivos:
                frontera[z].append((k, y))
            v = (3*z+signo)//2 if z%2 else z//2
            if y < siguiente.get(v, maximo):
                siguiente[v] = y
        capa = siguiente
        if not capa:
            break
    return frontera


def predecesores(n, trazas, fronteras, h, signo):
    v, u = trazas
    for d, z in enumerate(v[:h+1]):
        for k, y in fronteras.get(z, ()):
            if k > h:
                break
            if y < n:
                w, p = traza(y, k, signo)
                igual(w[-1], z, (n, d, k, y))
                yield dict(d=d, k=k, y=y, z=z, w=u[d], p=p[-1])
                break


def redes(rutas, V):
    """Cada visita agrupa una lista de pares (instante, representante).

    Unir consecutivos en vez de enlazarlos con un ancla conserva cada
    componente. Reiniciar su búsqueda en cada h por inundación. Aquí
    los itinerarios sí continúan más allá de la primera visita a 1.
    """
    por_valor = defaultdict(list)
    for r, (valores, _) in rutas.items():
        for j, z in enumerate(valores[:TOP+1]):
            por_valor[z].append((j, r))
    aristas = defaultdict(list)
    for lista in por_valor.values():
        lista.sort()
        for (_, x), (h, y) in zip(lista, lista[1:]):
            if x != y:
                aristas[h].append((x, y))
    del por_valor
    vecinos = {r: set() for r in rutas}
    modelos, antes, despues = {}, {}, {}
    for h in range(TOP+1):
        if not aristas[h] and h not in (16, 17, 18):
            continue
        for x, y in aristas[h]:
            vecinos[x].add(y)
            vecinos[y].add(x)
        libres = set(rutas)
        while libres:
            semilla = libres.pop()
            grupo = [semilla]
            for x in grupo:
                otros = vecinos[x] & libres
                grupo.extend(otros)
                libres.difference_update(otros)
            minimo = min(grupo)
            inclinado = min(grupo, key=lambda r: (V[r], r))
            for x in grupo:
                if h in (16, 17, 18):
                    modelos[x, h] = minimo, len(grupo)
                if x != minimo:
                    antes.setdefault(x, h)
                if x != inclinado:
                    despues.setdefault(x, h)
    igual(antes, despues, "el orden nuevo altera un plazo de red")
    return modelos, antes


def cruce(n, y, h):
    val, p = traza(n, h)
    otro, q = traza(y, h)
    for i, z in enumerate(val):
        if z in otro:
            j = otro.index(z)
            return dict(d=i, k=j, z=z, y=y, w=p[i], p=q[j])


def cita(n, datos):
    d, k, y, z, w, p = (datos[m] for m in ("d", "k", "y", "z", "w", "p"))
    a, b = traza(n, d)
    c, e = traza(y, k)
    igual((a[d], b[d], c[k], e[k], 0 < y < n), (z, w, z, p, True), ("cita", n))


def pendiente(x, A, d, y, B, k):
    """Propagar un par (constante, incremento). En cada división la
    paridad de la constante debe valer para todos los parámetros.
    """
    def imagen(n, s, j):
        for _ in range(j):
            igual(s%2, 0, (n, s, j))
            if n%2 == 1:
                n, s = 3*n+1, 3*s
            n, s = n//2, s//2
        return n, s

    igual(imagen(x, A, d), imagen(y, B, k), (x, y, d, k))


def familia(x, fila):
    cita(x, fila)
    A, B = numero(fila["paso_x"]), numero(fila["paso_y"])
    igual((A, 0 < B <= A, A > 0), (MODULO*numero(fila["paso_t"]), fila["para_todos"], True),
          ("incrementos", x))
    pendiente(x, A, fila["d"], fila["y"], B, fila["k"])


def negativos(x):
    fases = {}
    for r in (-1, -5, -17):
        z = r
        while z not in fases:
            fases[z] = r
            z = (3*z+1)//2 if z%2 else z//2
        igual(z, r, "ciclo negativo")
    mejor = None
    for z, r in fases.items():
        a, b, j = x, z, 0
        while a%2 == b%2:
            a = (3*a+1)//2 if a%2 else a//2
            b = (3*b+1)//2 if b%2 else b//2
            j += 1
        if mejor is None or (j, r, z) > mejor:
            mejor = j, r, z
    j, r, z = mejor
    return dict(prefijo=j, ciclo=r, fase=z)


def excursion(peso):
    total = 0
    for palabra in range(65536):
        w = peso
        for j in range(17, 33):
            w += palabra%2
            palabra //= 2
            if 2**j > 3**w:
                break
        else:
            total += 1
    return total


def comprueba_padre(n, filas, tr, saldo, prob):
    v, u = tr
    bits = "".join(str(z%2) for z in v[:16])
    w, c, sale = 0, 0, None
    for i in range(1, 17):
        impar = v[i-1]%2
        c = c if not impar else 3*c+2**(i-1)
        w += impar
        igual(3**w > 2**i and c > 0 and 2**i*v[i] == 3**w*n+c, True, ("afín", n, i))
        if sale is None and 3**(w-1) >= 2**i:
            sale = i
    igual(filas.pop((1, "prefijo")), ("exacto", dict(bits=bits, peso=w, c=c, visita16=v[16])), n)
    igual(filas.pop((6, "retorno")), ("excluido", dict(desde=1, hasta=16)), n)
    estado, f = filas.pop((7, "recibo"))
    igual((estado, numero(f["cota_abiertas"]), f["cabecera"]),
          ("pendiente" if n in saldo else "sobre", saldo.get(n), n%65536), n)
    igual(filas.pop((8, "excursion")), ("exacto", dict(firmes=prob[u[16]], total=65536)), n)
    # La guía impone los pesos de los sufijos de 1,2,3,4 pasos (0,1,1,2).
    z = n
    inversa = True
    for impar in [False, True, False, True]:
        if impar and z%3 != 2:
            inversa = False
            break
        z = (2*z-1)//3 if impar else 2*z
    igual(inversa, n%9 == 1, ("inversa", n))
    veredicto = "compatible" if sale is None and inversa else "fuera"
    igual(filas.pop((14, "guias")), (veredicto, dict(primera_diferencia=sale, resto9=n%9)), n)
    igual(filas, {}, n)


def comprueba_rep(n, filas, rutas, candidatos, menos, modelos):
    for h in (16, 17, 18):
        mejor = next((v for v in candidatos if max(v["d"], v["k"]) <= h), {})
        igual(filas.pop((2, f"socio{h}")), ("reunion" if mejor else "sin_socio", mejor), n)
        m, tamano = modelos[n, h]
        igual(filas.pop((10, f"horn{h}")),
              ("insat" if m < n else "sat", dict(minimo=m, tamano=tamano)), n)
        estado, red = filas.pop((12, f"red{h}"))
        camino = red["ruta"]
        igual((camino[0], camino[-1] < n, estado), (n, m < n, "cadena" if m < n else "minimo"), n)
        if m < n:
            for x, y in zip(camino, camino[1:]):
                igual(bool(set(rutas[x][0][:h+1]) & set(rutas[y][0][:h+1])), True, (x, y))
            cita(n, red["union"])
            igual(red["union"]["y"], camino[-1], n)
        else:
            igual(camino, [n], n)
        dic = {(False, False): "sin_cierre", (True, False): "solo_socio",
               (False, True): "solo_red", (True, True): "ambas"}
        igual(filas.pop((13, f"balance{h}")),
              (dic[bool(mejor), m < n], dict(enlaces=len(camino)-1)), n)
        if h == 17 and mejor:
            estado, datos = filas.pop((9, "directa17"))
            igual(estado, "familia", n)
            igual({c: datos[c] for c in mejor}, mejor, n)
            familia(n, datos)
        if m < n and not mejor:
            estado, datos = filas.pop((9, f"cadena{h}"))
            igual(estado, "familia", n)
            igual({c: datos[c] for c in red["union"]}, red["union"], n)
            familia(n, datos)
            a = datos["tres"]
            A, W, Y = (numero(a[c]) for c in "AWY")
            x, w, y = camino
            igual((x, w, n < w, 0 < Y <= A <= W, A%6**h, W%MODULO, Y%MODULO,
                   A%MODULO, max(a[c] for c in "dkef") <= h, a["tanda"], A),
                  (n, a["puente"], True, True, 0, 0, 0, 0, True, 2073+h, 2**a["a"]*3**a["b"]), n)
            pendiente(x, A, a["d"], w, W, a["k"])
            pendiente(w, W, a["e"], y, Y, a["f"])
    D = 1
    while 4*D <= n:
        D *= 2
    bajo = n if n < 3*D else n-D
    par = cruce(bajo+D, bajo, 64)
    igual(filas.pop((3, "pareja")), ("reunion" if par else "sin_cita",
          dict(D=D, i=bajo-2*D, alto=bajo+D, bajo=bajo, reunion=par)), n)
    igual(filas.pop((4, "negativos")), ("exacto", negativos(n)), n)
    v, u = rutas[n]
    repetido = next((dict(primera=v.index(z), segunda=i, visita=z)
                     for i, z in enumerate(v[:129]) if v.index(z) != i), {})
    igual(filas.pop((5, "fuga")),
          ("repeticion" if repetido else "sin_repeticion", repetido), n)
    igual(filas.pop((11, "menos17")), ("reunion", menos), n)
    otro, q = traza(n-1, 128)
    reloj = next((i for i in range(129) if v[i] == otro[i] and u[i] == q[i]), None)
    estado, datos = filas.pop((15, "vecino"))
    if reloj is None:
        igual((estado, datos), ("sin_balance", {}), n)
    else:
        igual((estado, datos["y"], datos["d"], datos["k"]),
              ("equilibrado", n-1, reloj, reloj), n)
        familia(n, datos)
    igual(filas, {}, n)


def borde(h):
    c = 1
    for i in range(1, h+1):
        a = 2**i
        for j in range(i+1):
            b = 3**j
            c = max(c, (max(a, b)-1)//abs(a-b))
    return c*h//3


def comprueba_mapa(n, filas, rutas, actuales, V, marcas, umbrales, bordes):
    valores, pesos = rutas[n]
    h = valores.index(1)
    A = V[n]
    igual(filas.pop((1, "altura")), ("exacto", dict(h=h, peso=pesos[h], incremento=str(A))), n)
    p = min(actuales, key=lambda r: (max(r["d"], r["k"]), r["d"], r["k"], r["y"]))
    d, k, y, z = (p[c] for c in ("d", "k", "y", "z"))
    H = max(d, k)
    igual(filas.pop((2, "primero")), ("reunion", dict(h=H, d=d, k=k, y=y, z=z)), n)
    estado, datos = filas.pop((9, "traslado"))
    B = numero(datos["incremento_y"])
    igual((estado, datos["peso_x"], datos["peso_y"], 0 < B <= A, numero(datos["incremento_z"])),
          ("familia", p["w"], p["p"], True, marcas[z]), n)
    pendiente(n, A, d, y, B, k)
    if d > 16:
        igual(filas.pop((7, "paso16")), ("posterior", dict(d=d)), n)
    else:
        etiqueta, regla = filas.pop((7, "paso16"))
        v, w = traza(y, k+16-d)
        a = max(0, w[-1]-pesos[16]-2)
        igual(etiqueta, "F4-76" if a <= 12 else "F4-237" if a <= 14 else "mas_tritos", n)
        igual((regla["tritos"], regla["peso_x"], regla["peso_y"], regla["k"], regla["y"]),
              (a, pesos[16], w[-1], k+16-d, y), n)
        paso = int(regla["paso_y"])
        igual(v[-1] == valores[16] and 0 < paso <= MODULO*3**a, True, ("criba", n))
        pendiente(n, MODULO*3**a, 16, y, paso, k+16-d)
    g = umbrales.get(n)
    estado, red = filas.pop((12, "umbral"))
    camino, citas = red["ruta"], red["citas"]
    igual((estado, red["h"], camino[0], len(camino)-1),
          ("minimo" if g is None else "cadena", g, n, len(citas)), ("umbral", n))
    if g is None:
        igual(camino, [n], n)
    else:
        igual(camino[-1] < n and V[camino[-1]] <= V[n], True, ("menor persistente", n))
        for x, y, (i, j, z) in zip(camino[:-1], camino[1:], citas, strict=True):
            igual((max(i, j) <= g, rutas[x][0][i], rutas[y][0][j]), (True, z, z), n)
            pendiente(x, V[x], i, y, V[y], j)
    etiqueta = "sin_menor" if g is None else ("adelanta" if g < H else "empata" if g == H else "retrasa")
    igual(filas.pop((13, "diferencia")), (etiqueta, dict(
        directo=H, red=g, ventaja=None if g is None else H-g)), n)
    igual(A%6**H == 0 and n+A > bordes[H], True, ("umbral aritmético", n))
    hasta = None
    if n <= bordes[H]:
        hasta = max((valores[i] << i)//3**pesos[i] for i in range(H))
        for r in range(n, hasta+1):
            v, w = traza(r, H-1)
            for i in range(H):
                for j, u in enumerate(v):
                    if u == valores[i]:
                        igual(2**i*3**w[j] <= 2**j*3**pesos[i], True, ("mejora", n, i, j))
    igual(filas.pop((14, "periodo")), ("borde" if hasta is None else "rival", dict(
        h=H, borde=bordes[H], hasta=hasta, exponente_dos=h, exponente_tres=TRITOS-pesos[h])), n)
    igual(filas, {}, n)


def controla(raiz, lote1, lote2):
    # Población tomada de otro recibo. No usar la misma lista que ensayo.py.
    ruta = raiz / "depuracion/fase4_20261218/evidencia/76.csv"
    with ruta.open(encoding="utf-8", newline="") as f:
        padres = sorted(int(v["padre"]) for v in csv.DictReader(f))
    archivo = raiz / "codexB/CodexBDieciseis/CodexBPendientes16.csv"
    with archivo.open(encoding="utf-8", newline="") as f:
        saldo = {int(v["padre"]): int(v["abiertas"]) for v in csv.DictReader(f)}
    igual((len(padres), len(set(padres)), len(saldo)), (6800, 6800, 446), "población")
    N = 2**373*3**14
    igual(all(a*10**7 >= N for a in saldo.values()), True, "umbral estricto")
    rutas = {r: traza(r, 512) for r in padres}
    V, marcas = {}, {1: 3**TRITOS}
    for r, (v, p) in rutas.items():
        h = v.index(1)
        igual(0 < h and TOP <= h+147, True, ("margen", r))
        s = 3**TRITOS
        for j in range(h-1, -1, -1):
            z = v[j]
            s, resto = divmod(s*2, 1 if z%2 == 0 else 3)
            igual((resto, s%3**147, 0 < z < 3**147, z*3**TRITOS <= s, marcas.setdefault(z, s)),
                  (0, 0, True, True, s), ("pendiente local", z))
        V[r] = s
        igual((s, s%MODULO), (2**h*3**(TRITOS-p[h]), 0), ("dos fórmulas", r))
        pendiente(r, s, h, 1, 3**TRITOS, 0)
    igual(len(marcas), 238146, "nodos")
    modelos, umbrales = redes(rutas, V)
    print("Red por capas y pendientes comprobada", len(umbrales), "con un menor")
    objetivos = {z for v, w in rutas.values() for z in v[:TOP+1]}
    frontera = adelante(max(padres), objetivos, 1, TOP)
    objetivos_menos = {z for r in padres for z in traza(r, 17, -1)[0]}
    negativa = adelante(max(padres), objetivos_menos, -1, 17)
    print("Visitas a comparar", len(objetivos), len(objetivos_menos))
    prob = {w: excursion(w) for w in {p[16] for v, p in rutas.values()}}
    bordes = {h: borde(h) for h in range(TOP+1)}
    primeros = leer(lote1)
    segundos = leer(lote2)
    c1, c2 = 0, 0
    for n in padres:
        caso, x, f = next(primeros)
        igual((caso, x), (f"P{n}", n), n)
        c1 += len(f)
        comprueba_padre(n, f, rutas[n], saldo, prob)
        candidatos = list(predecesores(n, rutas[n], frontera, TOP, 1))
        menos = next(predecesores(n, traza(n, 17, -1), negativa, 17, -1))
        caso, x, f = next(primeros)
        igual((caso, x), (f"N{n}", n), n)
        c1 += len(f)
        comprueba_rep(n, f, rutas, candidatos, menos, modelos)
        caso, x, f = next(segundos)
        igual((caso, x), (f"N{n}", n), n)
        c2 += len(f)
        comprueba_mapa(n, f, rutas, candidatos, V, marcas, umbrales, bordes)
    igual((next(primeros, None), next(segundos, None)), (None, None), "excedente")
    print("Controles correctos", c1, c2, "total", c1+c2)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raiz", type=Path, required=True)
    p.add_argument("--lote1", type=Path, required=True)
    p.add_argument("--lote2", type=Path, required=True)
    args = p.parse_args()
    controla(args.raiz, args.lote1, args.lote2)
