"""Elección del compañero con los relojes de la componente inicial."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, factor, hojas, paso
from control_sincronia import reducir
from reloj_terminales import F
from control_revision_ruta import origen


def filas(datos, nombre, h):
    with (datos/f"{nombre}{h}").open() as archivo:
        for linea in archivo:
            yield tuple(map(int, linea.split()))


def minimos(datos, h):
    L = 2 << h
    return {s: (w, tam) for s, w, _, tam, *_ in filas(datos, "base", h)
            if L <= w < 2*L and w % 2}


def directa(x, w):
    # Fecha relativa a H, cero significa que no se alcanza en las cinco fechas.
    for d in range(1, 6):
        menores = [marca(s) for s in hojas(x) if marca(s) < w]
        if menores:
            return d, min(menores)
        x = paso(x)
    return 0, -1


def guardar_base(datos, alturas, ruta):
    with ruta.open("w") as archivo:
        for h in alturas:
            H = 6*h//5
            for w, _ in sorted(minimos(datos, h).values()):
                exigir(elegido(w), w)
                x = origen(w)
                for _ in range(H+1):
                    x = paso(x)
                print(h, w, *directa(x, w), file=archivo)


def reloj(v, s):
    """Primera fecha de Z por suma de costes, sin prolongar el plazo de v."""
    a = origen(v)
    n = F(s)//36
    exigir(F(s) == 36*n+27, s)
    W, Z = 18*n+13, 27*n+20
    k = 0
    vistos = set()
    while a != s:
        exigir(a > 1 and a not in (W, Z) and a not in vistos, (v, s, a))
        vistos.add(a)
        if a % 3 == 2:
            a = (2*a-1)//3
            k -= 1
        elif a % 4 == 1:
            a = (3*a+1)//4
            k += 2
        elif a % 2 == 0 or F(a) % 4 == 1:
            a //= 2
            k += 1
        else:
            # Del terminal activo al destino de su flecha, antes de bajar.
            k += factor(a+1, 2)[0]+1
            a = F(a)//2
    return k + factor(s+1, 2)[0]+2


def verificar_fechas(v, s, H, x, K):
    n = F(s)//36
    Z = 27*n+20
    a = origen(v)
    I = None
    for i in range(K):
        exigir(a != Z, (v, s, i, K))
        if i >= H and I is None:
            r = reducir(a)
            if r and r[0] == n:
                _, d, u = r
                I = i+1
                J = K-3*u
                exigir(K == I+3*d+3+u, (v, I, K))
        a = paso(a)
        if i == H:
            exigir(a == x, (v, x, a))
    exigir(a == Z and I is not None, (v, s, K, a))
    return I, J, K


def etapa(s, w, fin):
    n = F(s)//36
    Z = 27*n+20
    for tipo, a in (("I", 18*n+13), ("J", Z)):
        if any(marca(t) < w for t in hojas(a)):
            return tipo, 0
    a = Z
    for d in range(1, fin+1):
        a = paso(a)
        if any(marca(t) < w for t in hojas(a)):
            return "K", d
    return "-", 0


def descuento(n, tipo):
    if tipo in ("K", "-"):
        return 0, 0
    if n % 3 == 0:
        return (3, 4) if tipo == "I" else (0, 3)
    u = int(n % 3 == 1)
    if tipo == "J":
        return 3*u, 3*u
    D = factor(40*n+29 if u else 10*n+7, 3)[0]
    return 3+u, 3+u+3*D


def certificado(n, tipo, fechas, mejor):
    lo, hi = descuento(n, tipo)
    for I, J, K in fechas.values():
        for nombre, fecha in (("I", I), ("J", J)):
            a, b = descuento(n, nombre)
            exigir(a <= K-fecha <= b, (n, nombre, a, b, I, J, K))
    indice = "IJK".index(tipo) if tipo != "-" else 2
    optimo = min(t[indice] for t in fechas.values())
    basta = all(v == mejor or fechas[mejor][2]+hi <= t[2]+lo for v, t in fechas.items())
    exigir(not basta or fechas[mejor][indice] == optimo, (n, tipo, mejor, fechas))
    return basta, fechas[mejor][indice] > optimo


def borde(datos):
    h, H, s, w = 20, 24, 9880107, 1424583
    fila, = (f for f in filas(datos, "base", h) if f[0] == s)
    grupo = {v: x for v, t, x in filas(datos, "grupos", h) if t == s}
    exigir(fila[1] == w == min(filter(elegido, grupo)) and fila[3] == len(grupo) == 4, fila)
    fechas = {}
    for v, x in sorted(grupo.items()):
        fechas[v] = verificar_fechas(v, s, H, x, reloj(v, s))
        I, J, K = fechas[v]
        a = origen(v)
        for i in range(I):
            exigir(all(marca(t) >= w for t in hojas(a)), (v, i, a))
            a = paso(a)
        exigir(65127 in hojas(a) and marca(65127) == 43418, (v, I, a))
        print("borde", h, w, v, I, J, K, a, 65127, 43418)
    exigir(etapa(s, w, 0) == ("I", 0), w)
    mejor = min(fechas, key=lambda v: fechas[v][2])
    exigir(mejor == 3422859 and certificado(F(s)//36, "I", fechas, mejor) == (False, True), w)
    exigir(fechas[1521271][0] == 25 < fechas[mejor][0] == 26, fechas)


def series(h, c, archivo):
    for d in (4, 5):
        a, b, g, m = (c[n+str(d)] for n in ("propio", "otros", "grupo", "elegido"))
        for serie, f, r, i in (("relevo_lados", a, b, a+b-g), ("relevo_reloj", m, g, m)):
            fila = dict(serie=serie, fecha="2026-12-17", indice=h, plazo=6*h//5+d,
                        total=c["total"], formula=f, copa=r, ambas=i)
            print(json.dumps(fila, separators=(",", ":")), file=archivo)


def medir(datos, h, previo, salida):
    H = 6*h//5
    base = minimos(datos, h)
    grupos = defaultdict(dict)
    for v, s, x in filas(datos, "grupos", h):
        if s in base:
            grupos[s][v] = x
    cuenta = Counter()
    for s, (w, tam) in sorted(base.items(), key=lambda par: par[1][0]):
        grupo = grupos[s]
        exigir(len(grupo) == tam and w in grupo, (h, s))
        K = {v: reloj(v, s) for v in grupo}
        mejor = min(grupo, key=lambda v: (K[v], v != w, v))
        tipo, demora = etapa(s, w, H+5-K[mejor])
        fechas = {}
        reales = {}
        for v, x in grupo.items():
            fechas[v] = verificar_fechas(v, s, H, x, K[v])
            d, u = directa(x, w)
            if v == w:
                exigir((d, u) == previo[w], (h, w, d, u))
            plazo = fechas[v]["IJK".index(tipo)]+demora if tipo != "-" else H+6
            exigir(d == (plazo-H if plazo <= H+5 else 0), (h, w, s, v, d, plazo, tipo))
            reales[v] = (d or 6, u)
        basta, error = certificado(F(s)//36, tipo, fechas, mejor)
        cuenta["varios"] += tam > 1
        cuenta["certificado"] += tam > 1 and basta
        cuenta["error_futuro"] += error
        ganador = min(grupo, key=lambda v: (reales[v][0], v != w, v))
        a, b, c = reales[w][0], reales[mejor][0], reales[ganador][0]
        cuenta["total"] += 1
        cuenta["lados"] += tam
        for d in (4, 5):
            for nombre, voto in (("propio", a <= d), ("grupo", c <= d), ("elegido", b <= d),
                                 ("ambos", max(a, b) <= d), ("otros", any(
                                     v != w and r[0] <= d for v, r in reales.items()))):
                cuenta[nombre+str(d)] += voto
        cuenta["pierde"] += c <= 4 < a <= 5
        cuenta["gana"] += c == 5 < a
        cuenta["falla"] += c < b
        if c <= 5 < a:
            cuenta[tipo] += 1
            cuenta["garantia"] += basta
            cuenta["mayor"] += any(v > w and d <= 5 for v, (d, _) in reales.items())
            cuenta["mayor_elegido"] += any(v > w and elegido(v) and d <= 5
                                            for v, (d, _) in reales.items())
            cuenta["solo_inferior"] += all(v < w for v, (d, _) in reales.items() if d <= 5)
        for v in sorted(grupo):
            d, u = reales[v]
            print(h, w, s, v, *fechas[v], tipo, demora, d if d <= 5 else 0,
                  u, int(v == mejor), int(v == ganador and d <= 5), int(basta), file=salida)
    return cuenta


def contraste(datos, alturas, ruta):
    with ruta.open() as archivo:
        previo = defaultdict(dict)
        for linea in archivo:
            h, w, d, u = map(int, linea.split())
            previo[h][w] = (d, u)
    if 20 in alturas:
        borde(datos)
    campos = ("total lados propio4 propio5 grupo4 grupo5 elegido4 elegido5 ambos4 ambos5 "
              "otros4 otros5 pierde gana falla I J K mayor mayor_elegido solo_inferior "
              "varios certificado garantia error_futuro").split()
    print("h", *campos)
    subtotales = [Counter(), Counter()]
    with ((ruta.parent/"lados.txt").open("w") as salida,
          (ruta.parent/"cruce_reloj_relevo_20261217.jsonl").open("w") as archivo):
        for h in alturas:
            c = medir(datos, h, previo[h], salida)
            exigir(c["total"] == len(previo[h]), h)
            series(h, c, archivo)
            print(h, *(c[k] for k in campos), flush=True)
            subtotales[int(h >= 19)].update(c)
    for nombre, c in zip(("13-18", "19-21", "total"), [*subtotales, sum(subtotales, Counter())]):
        if c:
            print(nombre, *(c[k] for k in campos))


def principal():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("accion", choices=["base", "medir"])
    opciones.add_argument("--datos", type=Path, required=True)
    opciones.add_argument("--alturas", nargs="+", type=int, choices=range(13, 22), required=True)
    opciones.add_argument("--salida", type=Path, required=True)
    args = opciones.parse_args()
    args.salida.mkdir(exist_ok=True, parents=True)
    alturas = sorted(set(args.alturas))
    ruta = args.salida/"propio.txt"
    if args.accion == "base":
        guardar_base(args.datos, alturas, ruta)
    else:
        contraste(args.datos, alturas, ruta)


if __name__ == "__main__":
    principal()
