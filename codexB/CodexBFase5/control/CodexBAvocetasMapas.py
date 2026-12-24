"""Contrastes independientes para los mapas de R653 y R966.

El cálculo literal sólo usa enteros de Python. La prueba de los tramos
por ventanas en los ficheros completos usa NumPy. No necesita Lean.
"""

import argparse
import csv
import gzip
import json
from pathlib import Path


def exige(prueba, *datos):
    if not prueba:
        raise ValueError(datos)


def atajo(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def camino(x, tope):
    vistos = {}
    for i in range(tope + 1):
        vistos[x] = i
        if x == 2:
            return vistos
        x = atajo(x)
    raise ValueError(("camino más largo que el techo declarado", x, tope))


def literal(base, h, i, tope):
    d = base ** h
    if base == 2:
        x, paso = i, d
        resto = i % 256
        tipo = 0
        z = i
        for _ in range(h):
            tipo += z % 2
            z = atajo(z)
    else:
        x, paso = 4 * i - 1, 4 * d
        tipo = 0
        z = i
        while z % 3 == 0:
            tipo += 1
            z //= 3
        resto = 2 ** tipo * z % 729 if tipo + 6 <= h else 0
    visitas = [camino(x + j * paso, tope) for j in range(4)]

    def pareja(j, k):
        a, b = visitas[j], visitas[k]
        return min(max(a[y], b[y]) for y in a.keys() & b.keys())

    p1 = pareja(0, 1)
    p2 = pareja(2, 3)
    if base == 2:
        valores = [max(p1, p2), max(pareja(0, 2), pareja(1, 3)),
                   max(pareja(0, 3), pareja(1, 2))]
    else:
        valores = [p1, p2]
    q = min(valores) if base == 2 else max(valores)
    mascara = sum(2 ** j for j, v in enumerate(valores) if q == v)
    return q, p1, p2, max(len(v) - 1 for v in visitas), mascara, tipo, resto


def lee(ruta, completo=False, literal_todos=False):
    tablas = {}
    muestra = {}
    pruebas = 0
    primero = ultimo = intervalo = 0
    fin = False
    with Path(ruta).open(encoding="ascii") as f:
        for linea in f:
            exige(not fin, ruta, "después del fin")
            k, *datos = linea.split()
            v = tuple(map(int, datos))
            if k == "mapa":
                base, h, bits, d, columnas, primero, ultimo, intervalo = v
                exige(d == base ** h and bits == (d - 1).bit_length(), ruta, k, v)
                exige(columnas == (d - 1 if base == 2 else 2 * d), ruta, k, v)
                prod = 0
                if completo:
                    exige(intervalo == 1, ruta, "no contiene todas las columnas")
                    import numpy as np
                    campos = np.empty((7, ultimo + 1 - primero), dtype=np.int64)
            elif k == "dato":
                i = v[0]
                exige(primero <= i <= ultimo and i == primero + (1 - primero) % intervalo
                      + prod * intervalo, ruta, v)
                prod += 1
                if completo:
                    campos[:, i - primero] = v[1:]
                if literal_todos or intervalo != 1 or i % 503 == 1:
                    observado = literal(base, h, i, v[4])
                    exige(v[1:] == observado, ruta, v, observado)
                    pruebas += 1
                if intervalo != 1:
                    muestra[i] = v[1:]
            elif k == "cortes":
                cortes = v
            elif k == "fin":
                fin = True
                exige(v == (ultimo - primero + 1,), ruta, k, v)
            else:
                tabla = tablas.setdefault(k, {})
                exige(v[0] not in tabla, ruta, k, v)
                tabla[v[0]] = v[1:]
    exige(fin, ruta, "incompleto")
    if intervalo:
        exige(prod == (ultimo - 1) // intervalo - ((primero - 2) // intervalo), ruta, prod)
    total = tablas["total"][0]
    n, suma, ahorro, mayor, donde, *tasas = total
    exige(n == ultimo + 1 - primero, ruta, total)
    exige(literal(base, h, donde, 4096)[0] == mayor, ruta, mayor, donde)
    hist = tablas["hist"]
    exige(sum(x[0] for x in tablas["mascara"].values()) == n, ruta, "máscaras")
    for j in range(5):
        exige(sum(v[j] for v in hist.values()) == n, ruta, "hist", j)
    for j, meta in [(0, suma), (3, suma + ahorro), (4, ahorro)]:
        exige(sum(i * v[j] for i, v in hist.items()) == meta, ruta, "suma", j)
    for limite, tasa in zip(cortes, tasas, strict=True):
        exige(sum(v[0] for i, v in hist.items() if i > bits * limite) == tasa, ruta, limite)
    for k in ("tipo", "zona", "resto"):
        grupo = tablas[k]
        for j in (0, 1, 2, *range(5, len(total))):
            exige(sum(v[j] for v in grupo.values()) == total[j], ruta, k, j)
        exige(min((-v[3], v[4]) for v in grupo.values()) == (-mayor, donde), ruta, k)
    tramos = tablas["tramo"]
    exige(set(tramos) == set(range(mayor)), ruta, "tramos")
    for i, (largo, izq, pref, suf) in tramos.items():
        exige(primero <= izq <= ultimo - largo + 1, ruta, i, izq)
        exige(0 < largo <= n and largo >= max(pref, suf), ruta, i, largo, pref, suf)
        if i:
            exige(largo <= tramos[i - 1][0], ruta, i)
    if completo:
        completo_numpy(ruta, tablas, campos, primero)
    return (base, h, bits, d, columnas, primero, ultimo, intervalo), cortes, tablas, muestra, pruebas


def completo_numpy(ruta, tablas, campos, primero):
    import numpy as np
    q, p1, p2, prof, mascara, tipo, resto = campos
    for j, v in enumerate([q, p1, p2, prof, prof - q]):
        h = np.bincount(v)
        observado = {i: n for i, n in enumerate(h) if n}
        exige(observado == {i: w[j] for i, w in tablas["hist"].items() if w[j]}, ruta, j)
    for tipo_nombre, v in [("mascara", mascara), ("tipo", tipo), ("resto", resto)]:
        h = np.bincount(v)
        exige({i: n for i, n in enumerate(h) if n} ==
              {i: w[0] for i, w in tablas[tipo_nombre].items() if w[0]}, ruta, tipo_nombre)
    # Los éxitos delimitan los tramos. Dos centinelas incluyen ambos bordes.
    for umbral, esperado in tablas["tramo"].items():
        cortes = np.r_[-1, np.flatnonzero(q <= umbral), q.size]
        saltos = np.diff(cortes)
        i = saltos.argmax()
        observado = saltos[i] - 1, primero + cortes[i] + 1, saltos[0] - 1, saltos[-1] - 1
        exige(observado == esperado, ruta, umbral, observado, esperado)


def mayor(a, b):
    """Valores máximos y, en empates, la primera columna."""
    return min(a, b, key=lambda par: (-par[0], par[1]))


def agrega(izquierda, derecha):
    if izquierda is None:
        return derecha
    if derecha is None:
        return izquierda
    v = [u + w for u, w in zip(izquierda, derecha, strict=True)]
    v[3:5] = mayor(izquierda[3:5], derecha[3:5])
    return tuple(v)


def pega(a, b):
    cab, cortes, ta, ma, na = a
    otra, densidades, tb, mb, nb = b
    exige(cab[:5] == otra[:5] and cab[6] + 1 == otra[5] and cab[7] == otra[7],
          "partes incompatibles", cab, otra)
    exige(cortes == densidades and ta.keys() == tb.keys(), "tablas incompatibles")
    resultado = {}
    for grupo in ("total", "tipo", "resto", "zona"):
        x, y = ta[grupo], tb[grupo]
        resultado[grupo] = {i: agrega(x.get(i), y.get(i)) for i in x.keys() | y.keys()}
    for grupo, campos in (("hist", 5), ("mascara", 1)):
        x, y = ta[grupo], tb[grupo]
        ceros = (0,) * campos
        resultado[grupo] = {i: tuple(p + q for p, q in zip(x.get(i, ceros), y.get(i, ceros),
                                                             strict=True))
                            for i in x.keys() | y.keys()}
    rachas = resultado["tramo"] = {}
    extremo = cab[6] + 1
    largo_a = extremo - cab[5]
    largo_b = otra[6] + 1 - extremo
    for i in range(resultado["total"][0][3]):
        la, ia, pa, sa = ta["tramo"].get(i, (0, cab[5], 0, 0))
        lb, ib, pb, sb = tb["tramo"].get(i, (0, extremo, 0, 0))
        largo, donde = mayor(mayor((la, ia), (lb, ib)), (sa + pb, extremo - sa))
        rachas[i] = (largo, donde, pa + pb if pa == largo_a else pa,
                     sa + sb if sb == largo_b else sb)
    return cab[:6] + otra[6:], cortes, resultado, ma | mb, na + nb


def controla_amplios(ruta, cab):
    """Los testigos de 128 bits se cotejan íntegramente con enteros de Python."""
    if not ruta.exists():
        return []
    resultado = []
    vistos = set()
    base, h, _, d, _, primero, ultimo, _ = cab
    for linea in ruta.read_text(encoding="ascii").splitlines():
        if not linea.startswith("amplio "):
            continue
        b, altura, i, *v = map(int, linea.split()[1:])
        exige((base, h) == (b, altura) and primero <= i <= ultimo and i not in vistos, ruta, i)
        vistos.add(i)
        datos = literal(base, h, i, 4096)
        exige(tuple(v) == datos[:5], ruta, i, v, datos)
        x, paso = (i, d) if base == 2 else (4 * i - 1, 4 * d)
        ramas = [camino(x + j * paso, 4096) for j in range(4)]
        pico = max(max(c) for c in ramas)
        j = next(j for j, c in enumerate(ramas) if pico in c)
        exige(pico >= 2 ** 64, ruta, i, "sin pico amplio")
        resultado.append((i, j, x + j * paso, ramas[j][pico], pico, pico.bit_length(), *v))
    return sorted(resultado)


def nivel_completo(rutas, exigir_logs=False):
    acumulado, amplios = None, []
    for ruta in rutas:
        parte = lee(ruta)
        registro = ruta.with_suffix(".log")
        exige(not exigir_logs or registro.is_file(), "sin registro", ruta)
        amplios.extend(controla_amplios(registro, parte[0]))
        acumulado = parte if acumulado is None else pega(acumulado, parte)
    exige(acumulado is not None, "falta nivel")
    cab, cortes, t, muestras, literales = acumulado
    n = cab[4]
    exige(cab[5] == 1 and cab[6] == n and t["total"][0][0] == n, cab, "nivel incompleto")
    exige(sum(v[0] for v in t["hist"].values()) == n, cab, "histograma incompleto")
    return cab, cortes, t, muestras, literales, amplios


def tolera(hist, potencia, indice=0):
    faltan = 0
    for q in sorted(hist, reverse=True):
        anterior = faltan + hist[q][indice]
        if anterior ** 5 > potencia:
            return q, faltan, anterior if q else None
        faltan = anterior
    return 0, faltan, None


def ventana(tramos, largo, n):
    if largo > n:
        return None, None
    q = max((u + 1 for u, v in tramos.items() if v[0] >= largo), default=0)
    return q, tramos[q - 1][1] if q else 1


def favorable(i, d):
    for a in range(d - 1):
        if i % 2 == 0:
            return a if i % 4 == 2 else None
        i = atajo(i)
    return None


def cuantil(hist, n, num, den):
    total = 0
    for q, v in sorted(hist.items()):
        total += v[0]
        if total * den >= num * n:
            return q
    raise ValueError((n, num, den))


def fila(nivel):
    cab, cortes, datos, _, literales, amplios = nivel
    base, h, bits, d, n, *_ = cab
    cuenta, suma, ahorro, maximo, donde, *tasas = datos["total"][0]
    exige(cuenta == n, cab)
    hist = datos["hist"]
    largos = (2, 3, 4, 5, 8, 16, 32, 64, 256, 1024)
    inicio = favorable(donde, h) if base == 2 else None
    plazos = [(l, *ventana(datos["tramo"], l, n)) for l in largos]
    q, f, g = tolera(hist, d ** (2 if base == 2 else 4))
    t, u, v = tolera(hist, d ** 4, 1) if base == 3 else (None, None, None)
    res = dict(base=base, altura=h, bits=bits, D=d, columnas=n, suma=suma, ahorro=ahorro,
               mediana=cuantil(hist, n, 1, 2), p90=cuantil(hist, n, 9, 10),
               p99=cuantil(hist, n, 99, 100), maximo=maximo, primero=donde,
               inicio_favorable=inicio, tolera=q, faltan=f, anterior=g,
               tolera_primera=t, faltan_primera=u, anterior_primera=v,
               literales=literales, amplios=len(amplios))
    for l, tiempo, i in plazos:
        if l <= 4:
            res[f"i{l}"] = i
        res[f"q{l}"] = tiempo
        if tiempo and l <= 4:
            exige(all(literal(base, h, j, 4096)[0] >= tiempo for j in range(i, i + l)),
                  "no es un tramo testigo", base, h, i, l)
    res.update({f"fallos_{k}": s for k, s in zip(cortes, tasas, strict=True)})
    return res


def listado(carpeta, base, h):
    rutas = carpeta.glob(f"{base}-{h}-*.txt")
    return sorted(rutas, key=lambda ruta: int(ruta.stem.split("-")[-1]))


def serie(carpeta, binaria, ternaria):
    for base, inicio, ultimo in [(2, 1, binaria), (3, 0, ternaria)]:
        for h in range(inicio, ultimo + 1):
            rutas = listado(carpeta, base, h)
            exige(rutas, "sin partes", base, h)
            nivel = nivel_completo(rutas, exigir_logs=(h >= (31 if base == 2 else 19)))
            exige(nivel[0][:2] == (base, h), "nombre incorrecto", base, h)
            yield nivel


def guarda(filas, ruta):
    with ruta.open("x", encoding="utf8", newline="") as f:
        salida = csv.DictWriter(f, fieldnames=filas[0].keys(), lineterminator="\n")
        salida.writeheader()
        salida.writerows(filas)


def informe(carpeta, binaria, ternaria, salida):
    filas = []
    grandes = []
    datos = []
    campos = ["base", "altura", "i", "rama", "entrada", "fecha", "pico", "bits",
              "q", "primera", "segunda", "hasta_dos", "mascara"]
    for nivel in serie(carpeta, binaria, ternaria):
        f = fila(nivel)
        filas.append(f)
        base, h = nivel[0][:2]
        for registro in nivel[-1]:
            grandes.append(dict(zip(campos, [base, h, *registro], strict=True)))
        print(base, h, f["columnas"], f["maximo"], f["tolera"], len(nivel[-1]), flush=True)
        datos.append(dict(cabecera=nivel[0][:5], cortes=nivel[1], tablas=nivel[2]))
    exige(filas, "sin datos")
    salida.mkdir(exist_ok=True)
    guarda(filas, salida / "CodexBAvocetasMapas.csv")
    if grandes:
        guarda(grandes, salida / "CodexBAvocetasPicos.csv")
    with gzip.open(salida / "distribuciones.json.gz", "xt", encoding="utf8") as f:
        json.dump(datos, f, separators=(",", ":"), sort_keys=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mapas", nargs="*", type=Path)
    p.add_argument("--completo", action="store_true", help="requiere intervalo uno")
    p.add_argument("--literal-todos", action="store_true", help="toda muestra almacenada")
    p.add_argument("--carpeta", type=Path, help="partes base-altura-primero.txt y registros .log")
    p.add_argument("--salida", type=Path, help="carpeta nueva para resultados")
    p.add_argument("--binaria", type=int, default=0)
    p.add_argument("--ternaria", type=int, default=-1)
    opciones = p.parse_args()
    if opciones.carpeta:
        if not opciones.salida or opciones.mapas or opciones.completo or opciones.literal_todos:
            p.error("para --carpeta usar --salida y elegir las alturas por base")
        informe(opciones.carpeta, opciones.binaria, opciones.ternaria, opciones.salida)
        return
    if not opciones.mapas:
        p.error("faltan mapas o --carpeta")
    for ruta in opciones.mapas:
        cab, _, t, _, n = lee(ruta, opciones.completo, opciones.literal_todos)
        amplios = controla_amplios(ruta.with_suffix(".log"), cab)
        print(cab[0], cab[1], "columnas", t["total"][0][0], "máximo", t["total"][0][3],
              "literales", n, "amplios", len(amplios),
              "tramos por ventanas", int(opciones.completo), flush=True)


if __name__ == "__main__":
    main()
