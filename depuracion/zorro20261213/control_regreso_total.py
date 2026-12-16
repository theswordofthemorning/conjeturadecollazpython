"""Primer regreso sin restricción, etiquetas y comparación de dos plazos."""
import argparse
import hashlib
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path


def exigir(prueba, datos):
    if not prueba:
        raise ArithmeticError(datos)


def factor(a, base):
    r = 0
    while a % base == 0:
        a //= base
        r += 1
    return r, a


def paso(a):
    return (3*a+1)//2 if a % 2 else a//2


def primero(l):
    x = 9*l+2
    for i in range(1, x.bit_length()+8):
        x = paso(x)
        if x % 9 == 2:
            return x//9, i
    raise ArithmeticError(l)


def entradas(j):
    z = 9*j+2
    for b in (0, 1):
        u = (4*z+1)//3**b
        r = 0
        while u % 3 == 0:
            x = 2**r*u-1
            for p in range(3):
                if x % 9 == 2:
                    yield x//9, 2*p+r+2
                    break
                x *= 4
            else:
                raise ArithmeticError((j, r, b))
            u //= 3
            r += 1


@lru_cache(maxsize=262144)
def hojas(a):
    hijos = []
    if a % 2 == 0:
        hijos.append(a//2)
    else:
        if a > 1 and a % 4 == 1:
            hijos.append((3*a+1)//4)
        r, v = factor(a+1, 2)
        if a > 1 and pow(3, r, 4)*v % 4 == 1:
            hijos.append(a//2)
    if a % 3 == 2:
        hijos.append((2*a-1)//3)
    if not hijos:
        return frozenset((a,))
    return frozenset().union(*(hojas(h) for h in hijos))


def prefijo(l, H):
    a = 9*l+2
    resultado = set()
    for _ in range(H+1):
        resultado.update(hojas(a))
        a = paso(a)
    return resultado


def probar(j):
    e, v = factor(4*j+1, 3)
    centro = 2**e*3*v-1
    comunes = hojas(centro)
    lista = sorted(entradas(j))
    exigir(len(lista) == len({l for l, _ in lista}) == 2*e+3, j)
    exigir(max(t for _, t in lista) == e+6, (j, lista))
    m, n = lista[0][0], lista[1][0]
    exigir(m % 4 != 2 and n in (2*m, 8*m+2) and n % 16 in (2, 6, 10), j)
    exigir(all(l % 16 == 14 for l, _ in lista[2:]), j)
    for l, t in lista:
        exigir(primero(l) == (j, t) and comunes <= hojas(9*l+2), (j, l, t))
    return lista


def bordes(tope, origenes):
    cuentas = Counter(len(probar(j)) for j in range(tope))
    for l in range(origenes):
        j, t = primero(l)
        exigir((l, t) in entradas(j), (l, j))
    print("Destinos", tope, "orígenes", origenes, "tamaños", sorted(cuentas.items()), flush=True)
    for h, k in ((12, 2427), (13, 2427), (19, 854395), (29, 636291451)):
        H = 6*h//5
        l = 9*k+2
        s = 6*l+1
        j, t = primero(l)
        a = prefijo(l, H)
        b = {s} | prefijo(j, max(0, H-t))
        exigir((a == b) == (h != 12), (h, a, b))
        if h == 12:
            exigir(36320671 in b-a, h)
        print("Borde", h, H, k, t, sorted(a), sorted(b))


def guardar(f, nombre, h, H, votos):
    n, a, b, c = votos
    datos = dict(serie=nombre, fecha="2026-12-16", indice=h, plazo=H, total=n,
                 formula=a, copa=b, ambas=c)
    print(json.dumps(datos, ensure_ascii=False, separators=(",", ":")), file=f)


def leer(ruta):
    sello = hashlib.sha256(ruta.read_bytes()).hexdigest()
    exigir(sello+"  "+ruta.name in Path(__file__).with_name("evidencia_sumideros.txt").read_text(), ruta)
    print(sello, " "+ruta.name)
    filas = [list(map(int, linea.split())) for linea in ruta.read_text().splitlines()]
    datos = {v: (mn, num, et, s) for v, mn, num, et, s in filas}
    exigir(len(datos) == len(filas), ruta)
    return datos


def comparar(carpeta, h, H, salida, ejemplos):
    L = 2**(h+1)
    actual = leer(carpeta/f"p{h}_0")
    tarde = leer(carpeta/f"p{h}_5")
    exigir(tarde.keys() <= actual.keys(), h)
    resumen = Counter()
    casos = set()

    def voto(nombre, a, b):
        resumen[nombre, 0] += 1
        resumen[nombre, 1] += int(a)
        resumen[nombre, 2] += int(b)
        resumen[nombre, 3] += int(a and b)

    for v, (mn, num, et, fondo) in actual.items():
        k = v//2
        l = 9*k+2 if v % 2 else k
        r, u = factor(3*l+1, 2)
        s = 3*l if 3**r*u % 4 == 3 else 6*l+1
        j, t = primero(l)
        vivo = v in tarde
        exigir(v >= L and t == r+2 and k < L and num > 0 and fondo > 1, v)
        for extra, tabla in ((0, actual), (5, tarde)):
            a = prefijo(l, H+extra)
            b = {s} | prefijo(j, max(0, H+extra-t))
            if v in tabla:
                _, lados, total, _ = tabla[v]
                exigir(len(a) <= total and (lados > 1 or len(a) == total), (v, extra, len(a), total))
            exigir(a == b or t > H+extra, (v, extra))
            if h >= 20:
                exigir(a == b, (v, extra))
            voto("etiquetas_largas" if extra else "etiquetas_cortas", t > H+extra, a != b)
        voto("conserva_regreso", v % 16 == 7, vivo)
        if mn//2 < k:
            m = mn//2
            e, _ = factor(4*m+1, 3)
            lista = probar(9*m+2)
            exigir(len(lista) == 7+2*e and max(i for _, i in lista) == e+8, (v, m))
            voto("fibra_perdida", e == 5, vivo)
            voto("segundo_perdido", lista[0][0] < L, lista[1][0] < L)
        if v % 16 != 7:
            continue
        exigir(j % 9 == 2, j)
        if j//9 < L:
            continue
        voto("plazo_exterior", t == 5, vivo)
        i, a = t, j
        while i <= H+5 and a % 4 != 2:
            a, delta = primero(a)
            i += delta
        alcanza = i <= H+5
        voto("rama_exterior", alcanza, vivo)
        clave = (t == 5, alcanza, vivo)
        if clave not in casos:
            casos.add(clave)
            print(h, H, v, j//9, t, i, a, int(alcanza), int(vivo), file=ejemplos)
    print("Nivel", h, H, len(actual), len(tarde), flush=True)
    for nombre in sorted({s for s, _ in resumen}):
        guardar(salida, nombre, h, H+5 if nombre == "etiquetas_largas" else H,
                [resumen[nombre, i] for i in range(4)])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("ejemplos", type=Path)
    p.add_argument("--destinos", type=int, required=True)
    p.add_argument("--origenes", type=int, required=True)
    a = p.parse_args()
    exigir(a.destinos > 0 and a.origenes > 0, a)
    bordes(a.destinos, a.origenes)
    with a.salida.open("w", encoding="utf-8") as f, a.ejemplos.open("w", encoding="utf-8") as g:
        print("h H v b t fecha indice alcanza sigue_pendiente", file=g)
        for h, H in ((12, 12), (16, 16), (20, 24), (21, 25)):
            comparar(a.datos, h, H, f, g)


if __name__ == "__main__":
    main()
