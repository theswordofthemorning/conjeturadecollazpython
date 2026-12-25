"""Ensayo conjunto 1. Se ejecuta sólo con argumentos y fuera del generador SQLite.

La salida es un registro de pruebas por caso. No se deducen afirmaciones
universales de la clasificación de los 6800 representantes.
"""

import argparse
from collections import Counter, defaultdict, deque
import csv
import gzip
from itertools import combinations
import json
from pathlib import Path

MODULO = 589824
PLAZOS = (16, 17, 18)
LARGO = 128


def exigir(condicion, mensaje):
    if not condicion:
        raise ValueError(mensaje)


def filas(ruta):
    with ruta.open(encoding="utf-8", newline="") as archivo:
        for fila in csv.DictReader(archivo):
            yield {k: int(v) for k, v in fila.items() if k != "ppb_redondeadas"}


def traza(x, h, signo=1):
    """Entrada, reloj desde cero y peso anterior al paso. El atajo continúa tras 1."""
    w = 0
    for i in range(h+1):
        yield x, i, w
        impar = x % 2
        x = ((1+2*impar)*x+signo*impar)//2
        w += impar


def minimo(i):
    w, potencia = 0, 1
    while potencia < (1 << i):
        potencia *= 3
        w += 1
    return w


def menor(n, objetivo, h, signo):
    """Primer reloj del socio y mínimo socio en él. Devuelve None al agotar el cuadro.

    Desde y<n la visita después de r pasos de cualquiera de los dos
    mapas es a lo sumo (3/2)^r n - 1. La igualdad debe admitirse.
    """
    niveles = [objetivo]
    for k in range(h+1):
        if not niveles:
            break
        y = min(niveles)
        if y < n:
            return k, y
        if k == h:
            break
        r = h-k-1
        techo = (3**r*n >> r)-1
        siguientes = []
        for z in niveles:
            if 2*z <= techo:
                siguientes.append(2*z)
            otro, resto = divmod(2*z-signo, 3)
            if resto == 0 and 0 < otro <= techo:
                siguientes.append(otro)
        niveles = siguientes


def directas(n, plazos, signo=1):
    """Mínimo lexicográfico (d,k,y) en cada cuadrado, sin restringir y al catálogo."""
    salidas = {}
    for z, d, w in traza(n, max(plazos), signo):
        pendientes = [h for h in plazos if h >= d and h not in salidas]
        if not pendientes:
            break
        hallado = menor(n, z, max(pendientes), signo)
        if hallado is None:
            continue
        k, y = hallado
        v, _, p = list(traza(y, k, signo))[-1]
        exigir(0 < y < n and v == z, ("inversión", n, y, d, k))
        for h in pendientes:
            if k <= h:
                salidas[h] = dict(d=d, k=k, y=y, z=z, w=w, p=p)
    return salidas


def enlace(n, y, h):
    """Primer cruce de dos orígenes concretos a relojes independientes."""
    visitas = {}
    for z, k, p in traza(y, h):
        visitas.setdefault(z, (k, p))
    for z, d, w in traza(n, h):
        if z in visitas:
            k, p = visitas[z]
            return dict(d=d, k=k, y=y, z=z, w=w, p=p)


def levantar(x, datos):
    """Progresión de x dentro de su padre. y no tiene que pertenecer al catálogo."""
    d, k, y, w, p = (datos[c] for c in ("d", "k", "y", "w", "p"))
    a, b = max(16, d), max(2, p-w)
    A = 2**a * 3**b
    B = 2**(a-d+k) * 3**(b+w-p)
    exigir(A % MODULO == 0 and 0 < y < x, "origen o socio")
    exigir((A >> d)*3**w == (B >> k)*3**p, "incrementos")
    return dict(datos, paso_x=A, paso_y=B, paso_t=A//MODULO, para_todos=B <= A)


def tres_padres(ruta, h):
    """Mantiene las dos aristas, el no del cuadrado y los tres restos en R2089."""
    x, w, y = ruta
    p, q = enlace(x, w, h), enlace(w, y, h)
    d, k, e, f = p["d"], p["k"], q["d"], q["k"]
    u, v = p["w"]-p["p"], q["w"]-q["p"]
    a = max(h, 16+max(0, d-k, d-k+e-f), d, d-k+e)
    b = max(h, 2-min(0, u, u+v))
    A = 2**a * 3**b
    W = 2**(a-d+k) * 3**(b+u)
    Y = 2**(a-d+k-e+f) * 3**(b+u+v)
    exigir(A % 6**h == 0 and all(s % MODULO == 0 for s in (A, W, Y)), "período")
    exigir(0 < y < x < w and 0 < Y <= A <= W, "orden de los tres padres")
    for i, j, s, t, dif in ((d, k, A, W, u), (e, f, W, Y, v)):
        exigir(s % 2**i == t % 2**j == 0, "arista sin paridades")
        exigir((s >> i)*3**max(0, dif) == (t >> j)*3**max(0, -dif), "pendientes")
    return dict(puente=w, d=d, k=k, e=e, f=f, A=A, W=W, Y=Y, a=a, b=b,
                tanda=2090+h-17)


def grafo(muestra, h):
    """Dos representantes se conectan si sus ventanas cerradas comparten un valor."""
    visitas = defaultdict(list)
    for n in muestra:
        for z in {v for v, _, _ in traza(n, h)}:
            visitas[z].append(n)
    vecinos = {n: set() for n in muestra}
    for grupo in visitas.values():
        for x, y in combinations(grupo, 2):
            vecinos[x].add(y)
            vecinos[y].add(x)
    return vecinos


def clausulas(muestra, h):
    """SAT de Horn. En cada encuentro imponer ambas implicaciones.

    El ancla de una visita enlaza al resto sin materializar una clique.
    Se vuelve a recorrer el mapa para no depender de las aristas de grafo().
    """
    origen = {}
    implica = defaultdict(set)
    for n in reversed(muestra):
        v = n
        for _ in range(h+1):
            a = origen.setdefault(v, n)
            if a != n:
                implica[a].add(n)
                implica[n].add(a)
            v = v//2 if v % 2 == 0 else (3*v+1)//2
    return implica


def sat(n, implica):
    """Añadir n verdadero y todos los menores falsos. La clausura mínima es un modelo
    salvo que alcance un menor, en cuyo caso su derivación prueba inconsistencia.
    """
    ciertos = {n}
    cola = [n]
    while cola:
        for y in implica.get(cola.pop(), ()):
            if y not in ciertos:
                ciertos.add(y)
                cola.append(y)
    return min(ciertos), len(ciertos)


def camino(n, vecinos):
    previo = {n: None}
    cola = deque([n])
    while cola:
        y = cola.popleft()
        if y < n:
            ruta = []
            while y is not None:
                ruta.append(y)
                y = previo[y]
            return ruta[::-1]
        for v in sorted(vecinos[y]):
            if v not in previo:
                previo[v] = y
                cola.append(v)
    return [n]


def componer(ruta, h):
    d, k = 0, 0
    for a, b in zip(ruta, ruta[1:]):
        paso = enlace(a, b, h)
        exigir(paso is not None, "arista ficticia")
        d, k = d+max(0, paso["d"]-k), paso["k"]+max(0, k-paso["d"])
    z, _, w = list(traza(ruta[0], d))[-1]
    v, _, p = list(traza(ruta[-1], k))[-1]
    exigir(z == v and ruta[-1] < ruta[0], "cadena sin reunión")
    return dict(d=d, k=k, y=ruta[-1], z=z, w=w, p=p)


def excursion(w):
    """Tras el prefijo de 16, t uniforme módulo 2^16. Firmeza multiplicativa."""
    vivos = {w: 1}
    for j in range(17, 33):
        otros = Counter()
        for u, cuantos in vivos.items():
            for v in (u, u+1):
                if 3**v >= 2**j:
                    otros[v] += cuantos
        vivos = otros
    return sum(vivos.values())


def calcos(n):
    """Coincidencia más larga de paridades con fases de tres ciclos negativos."""
    mejor = (-1, 0, 0)
    for raiz in (-1, -5, -17):
        v = raiz
        while True:
            delta = n-v
            largo = (delta & -delta).bit_length()-1
            mejor = max(mejor, (largo, raiz, v))
            v = v//2 if v%2 == 0 else (3*v+1)//2
            if v == raiz:
                break
    largo, raiz, v = mejor
    return dict(prefijo=largo, ciclo=raiz, fase=v)


def primera_repeticion(visitas):
    horas = {}
    for z, d, _ in visitas:
        if z in horas:
            return dict(primera=horas[z], segunda=d, visita=z)
        horas[z] = d


def gao(n, visitas):
    """n con n-1 en el mismo tiempo y con el mismo peso. Sin cortar al pasar por 1."""
    for (z, d, w), (v, _, p) in zip(visitas, traza(n-1, LARGO), strict=True):
        if z == v and w == p:
            return dict(d=d, k=d, y=n-1, z=z, w=w, p=p)


def par_alto(n):
    D = 1 << (n.bit_length()-2)
    i = n % D
    bajo, alto = 2*D+i, 3*D+i
    exigir(0 < i < D and n in (bajo, alto), "columna inválida")
    cruce = enlace(alto, bajo, 64)
    return dict(D=D, i=i, alto=alto, bajo=bajo, reunion=cruce)


def familia(n, visitas, saldo, excursion_por_peso):
    inicial = visitas[:17]
    z, _, w = inicial[-1]
    bits = "".join(str(v%2) for v, _, _ in inicial[:-1])
    c = z*2**16 - 3**w*n
    salida = next((i for _, i, p in inicial if p != minimo(i)), None)
    exigir(all(3**p >= 2**i for _, i, p in inicial), "padre sin firmeza")
    yield 1, "prefijo", "exacto", dict(bits=bits, peso=w, c=c, visita16=z)
    # Cada palabra con al menos un impar tiene término independiente positivo.
    exigir(c > 0 and all(3**p > 2**i for _, i, p in inicial[1:]), "ciclo corto posible")
    yield 6, "retorno", "excluido", dict(desde=1, hasta=16)
    yield 7, "recibo", "sobre" if n not in saldo else "pendiente", dict(
        cota_abiertas=saldo.get(n), cabecera=n % 65536)
    yield 8, "excursion", "exacto", dict(firmes=excursion_por_peso[w], total=65536)
    doble = salida is None and n % 9 == 1
    yield 14, "guias", "compatible" if doble else "fuera", dict(
        primera_diferencia=salida, resto9=n % 9)


def representante(n, visitas, redes, sat_por_h):
    candidato = directas(n, PLAZOS)
    for h in PLAZOS:
        hallado = candidato.get(h)
        yield 2, f"socio{h}", "reunion" if hallado else "sin_socio", hallado or {}
        minimo_sat, cuantos = sat(n, sat_por_h[h])
        yield 10, f"horn{h}", "sat" if minimo_sat == n else "insat", dict(
            minimo=minimo_sat, tamano=cuantos)
        ruta = camino(n, redes[h])
        hay = len(ruta) > 1
        exigir(hay == (minimo_sat < n), ("SAT y red difieren", n, h))
        datos = dict(ruta=ruta)
        if hay:
            datos["union"] = componer(ruta, h)
            exigir(hallado or len(ruta) > 2, "falso aumento")
        yield 12, f"red{h}", "cadena" if hay else "minimo", datos
        estado = ("ambas" if hay else "solo_socio") if hallado else (
            "solo_red" if hay else "sin_cierre")
        yield 13, f"balance{h}", estado, dict(enlaces=len(ruta)-1)
        if hay and not hallado:
            regla = levantar(n, datos["union"])
            regla["tres"] = tres_padres(ruta, h)
            yield 9, f"cadena{h}", "familia" if regla["para_todos"] else "puntual", regla
    if 17 in candidato:
        regla = levantar(n, candidato[17])
        yield 9, "directa17", "familia" if regla["para_todos"] else "puntual", regla
    par = par_alto(n)
    yield 3, "pareja", "reunion" if par["reunion"] else "sin_cita", par
    yield 4, "negativos", "exacto", calcos(n)
    repetida = primera_repeticion(visitas)
    yield 5, "fuga", "repeticion" if repetida else "sin_repeticion", repetida or {}
    menos = directas(n, (17,), -1).get(17)
    yield 11, "menos17", "reunion" if menos else "sin_socio", menos or {}
    v = gao(n, visitas)
    yield 15, "vecino", "equilibrado" if v else "sin_balance", levantar(n, v) if v else {}


def decimal_grande(v):
    if isinstance(v, int) and not -(1 << 63) <= v < 1 << 63:
        return str(v)
    if isinstance(v, (tuple, list)):
        return [decimal_grande(t) for t in v]
    if isinstance(v, dict):
        return {k: decimal_grande(t) for k, t in v.items()}
    return v


def ensayar(raiz):
    fichero = raiz / "depuracion/zorro20261213/padres_tres_20261215.txt"
    muestra = sorted(int(l.split()[0]) for l in fichero.read_text(encoding="utf-8").splitlines())
    recibo = raiz / "depuracion/fase4_20261218/evidencia/recibo16/pendientes.csv"
    saldo = {v["padre"]: v["recibida"] for v in filas(recibo)}
    exigir(len(muestra) == len(set(muestra)) == 6800, "catálogo")
    exigir(len(saldo) == 446 and saldo.keys() <= set(muestra), "recibo")
    redes = {h: grafo(muestra, h) for h in PLAZOS}
    sat_por_h = {h: clausulas(muestra, h) for h in PLAZOS}
    excursion_por_peso = {w: excursion(w) for w in range(11, 17)}
    for n in muestra:
        visitas = list(traza(n, LARGO))
        yield f"P{n}", n, "padre", list(familia(n, visitas, saldo, excursion_por_peso))
        yield f"N{n}", n, "representante", list(representante(n, visitas, redes, sat_por_h))


def escribir(raiz, salida):
    cuenta = Counter()
    casos = 0
    with salida.open("xb") as f:
        with gzip.GzipFile(filename="", fileobj=f, mode="wb", compresslevel=6, mtime=0) as z:
            for caso in ensayar(raiz):
                casos += 1
                for metodo, prueba, estado, datos in caso[3]:
                    cuenta[metodo, prueba, estado] += 1
                linea = json.dumps(decimal_grande(caso), ensure_ascii=False, separators=(",", ":"))
                z.write((linea+"\n").encode("utf-8"))
    print("Casos", casos, "observaciones", sum(cuenta.values()))
    for k in sorted(cuenta):
        print(*k, cuenta[k])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raiz", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    args = p.parse_args()
    escribir(args.raiz, args.salida)
