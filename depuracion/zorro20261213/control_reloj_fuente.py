"""Relojes, primeros regresos a 2 módulo 9 y apoyos perdidos."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path


def exigir(prueba, dato):
    if not prueba:
        raise ArithmeticError(dato)


def paso(a):
    return (3*a+1)//2 if a % 2 else a//2


def codigo(l):
    return 2*(l//9)+1 if l % 9 == 2 else 2*l


def indice(v):
    return 9*(v//2)+2 if v % 2 else v//2


def terminal(l):
    a = 3*l+1
    while a % 2 == 0:
        a = 3*(a//2)
    return 3*l if a % 4 == 3 else 6*l+1


def inversa(n):
    a = 36*n+27
    r = 0
    while a % 3 == 0:
        a //= 3
        r += 1
    s = a*2**r-1
    l = s//3 if s % 3 == 0 else s//6
    exigir(s == terminal(l) and l % 8 in (1, 5, 7), (n, s))
    return l, r-2


def regreso(l):
    a = 9*l+2
    for i in range(1, a.bit_length()+4):
        a = paso(a)
        if a % 9 == 2:
            return i, a//9
    raise ArithmeticError(l)


def comprobar(l):
    t, j = regreso(l)
    if l % 4 == 0:
        exigir((t, j) == (2, 3*(l//4)), l)
        return j, None
    if l % 8 == 3:
        exigir((t, j) == (3, 3*(l//8)+1), l)
        return j, None
    exigir(j % 3 == 2, (l, t, j))
    n = j//3
    b, d = inversa(n)
    s = terminal(l)
    exigir(l == b and t == d+(4 if s == 3*l else 3), (l, j))
    c = 24*n+17
    x = 9*l+2
    for _ in range(d):
        exigir(x % 4 == 3 and x != c and 2*x < 3*c, (l, c, x))
        x = paso(x)
    exigir(x == (2*c+1 if s == 3*l else c), (l, c, x))
    return j, d


def techo(h):
    if h % 18 in (11, 12, 13):
        return h+15-h % 18
    return h+int(h % 2 == 0 or h % 18 == 1)


def bordes(tope, altura):
    vistos = set()
    for l in range(tope):
        if l % 4 != 2:
            j, _ = comprobar(l)
            exigir(j not in vistos, (l, j))
            vistos.add(j)
    for j in range(tope):
        l = (4*(j//3), 8*(j//3)+3, None)[j % 3]
        if l is None:
            l = inversa(j//3)[0]
        exigir(regreso(l)[1] == j, (l, j))
    print("Índices", tope, "regresos", len(vistos), "inversas", tope)
    mayor = -1
    for h in range(altura+1):
        for k in range(2**h | 1, 2**(h+1), 2):
            for l in (k, 9*k+2):
                if l % 8 in (1, 5, 7) and codigo(l)//2 == k:
                    x = terminal(l)+1
                    d = (x & -x).bit_length()-3
                    mayor = max(mayor, d)
        exigir(mayor == techo(h), (h, mayor))
        print("Máximo", h, mayor, "plazo", 6*h//5)


def sin_ruta(x, c):
    if x <= c:
        return x < c
    if not sin_ruta(x//2, c):
        return False
    if x % 4 == 1 and not sin_ruta((3*x+1)//4, c):
        return False
    return x % 3 != 2 or sin_ruta((2*x-1)//3, c)


def excepciones():
    for h, c in ((0, 17), (1, 593), (2, 161), (4, 1457), (11, 86093441), (12, 86093441)):
        l, d = inversa(c//24)
        exigir(c % 24 == 17 and codigo(l)//2 < 2**(h+1) and d > 6*h//5, (h, c))
        for k in range(2**(h+1)):
            for x in (9*k+2, 81*k+20):
                for i in range(6*h//5+1):
                    exigir(sin_ruta(x, c), (h, c, k, i, x))
                    x = paso(x)
        print("Ausencia global", h, c, "código", codigo(l), "fecha propia", d)


def medir(ruta, h, H, salida, casos):
    resumen = Counter()
    ramas = Counter()
    exponentes = Counter()
    muestras = set()
    L = 2**(h+1)
    total = 0
    sello = hashlib.sha256(ruta.read_bytes()).hexdigest()
    exigir(sello+"  "+ruta.name in Path(__file__).with_name("evidencia_sumideros.txt").read_text(), ruta)
    print(sello, " "+ruta.name)

    def voto(serie, a, b):
        resumen[serie, 0] += 1
        resumen[serie, 1] += int(a)
        resumen[serie, 2] += int(b)
        resumen[serie, 3] += int(a and b)

    for fila in ruta.read_text().splitlines():
        v, menor, tamano, hojas, fondo = map(int, fila.split())
        total += 1
        l = indice(v)
        k = v//2
        j, d = comprobar(l)
        exigir(codigo(l) == v and d <= techo(h) and L <= v < 2*L, v)
        exigir(menor <= v and fondo > 1 and hojas > 0, v)
        exterior = codigo(fondo//(3 if fondo % 3 == 0 else 6))//2 >= L
        exigir(exterior or H < techo(h), (h, H, v, fondo))
        voto("exterior_fuente", exterior, tamano == 1)
        tres = v % 16 == 7
        perdido = menor//2 < k
        voto("rama_fuente", tres, perdido)
        if tres:
            exigir(j % 9 == 2 and d >= 1, (v, j, d))
            b = j//9
            if d == 1:
                exigir(k % 32 == 19 and 32*b+1 == 27*k and perdido, (v, b))
            else:
                exigir(k % 32 != 19 and 81*k+5 <= 64*b, (v, b))
            ramas[d] += 1
            voto("salto_fuente", d == 1, b < L)
            voto("interior_fuente", b < L, perdido)
        if not perdido:
            continue
        m = menor//2
        a, r = inversa(3*m)
        u = codigo(a)
        exigir(menor % 2 == 1 and m % 8 not in (3, 5, 7) and regreso(a)[1] == 9*m+2, (v, m))
        exigir(2*v <= 27*m+6 and (m % 4 or v <= 9*m+2), (v, m))
        exigir(m % 8 != 1 or 4*v <= 27*m+5, (v, m))
        exigir(H < techo(h) or (u >= v and 1 <= r <= 6), (v, m, u, r))
        e = r-1
        exigir((4*m+1) % (3**(e+1)) != 0 and (4*m+1) % (3**e) == 0, (m, r))
        exponentes[e] += 1
        igualdad = 4*k == 27*m+6
        voto("borde_omitido", igualdad, e == 5)
        voto("origen_omitido", u == v, u//2 < L)
        voto("orden_omitido", u < v, e > 5)
        for nombre, condicion in (("igualdad", igualdad), ("quinto", e == 5),
                                  ("anterior", u < v), ("alto", e > 5)):
            if condicion and nombre not in muestras:
                print(h, H, nombre, v, k, m, e, u, fondo, file=casos)
                muestras.add(nombre)
    print("Plazo", h, H, "lados", total, "rama tres", sorted(ramas.items()), "e", sorted(exponentes.items()))
    for nombre in sorted({s for s, _ in resumen}):
        n, a, b, c = (resumen[nombre, i] for i in range(4))
        fila = dict(serie=nombre, fecha="2026-12-16", indice=h, plazo=H,
                    total=n, formula=a, copa=b, ambas=c)
        print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=salida)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("ejemplos", type=Path)
    p.add_argument("--tope", type=int, required=True)
    p.add_argument("--altura", type=int, required=True)
    a = p.parse_args()
    exigir(a.tope > 0 and a.altura >= 0, a)
    bordes(a.tope, a.altura)
    excepciones()
    with a.salida.open("w", encoding="utf-8") as f, a.ejemplos.open("w", encoding="utf-8") as g:
        print("h H caso v k m e antecedente sumidero", file=g)
        for j in (0, 5):
            for h, base in ((12, 12), (16, 16), (20, 24), (21, 25)):
                medir(a.datos/f"p{h}_{j}", h, base+j, f, g)


if __name__ == "__main__":
    main()
