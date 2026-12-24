"""Contar literalmente la lista de R1193 y controlar el barrido por sufijos.

Usa sólo enteros. El modo --ejecutable repite los pisos pequeños con
varias particiones y compara cada salida conservada y su plazo.
El modo --tabla comprueba la cobertura, los máximos y sus copias, y
puede producir un resumen de una fila por altura.
"""

import argparse
import csv
import io
import math
import subprocess
from pathlib import Path


CAMPOS = (
    "d,w,indices,firmas,anteriores,bajas,conservadas,copias,unicas,max_copias,"
    "q,primera,peores,suma,suma_q,amplias,dobles,triples,multiples,diametro,ejemplo,mas"
).split(",")
MODULO = 2**64


def exige(condicion, motivo):
    if not condicion:
        raise ValueError(motivo)


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def datos(d, i):
    x = i
    alto = 3*2**d+i
    minimo = alto
    peso = 0
    for _ in range(d):
        peso += x % 2
        x = paso(x)
        alto = paso(alto)
        minimo = min(minimo, alto)
    exige(alto == x+3*3**peso, (d, i, "firma"))
    return (peso, x), minimo


def relojes(w, y):
    # En la fecha q se incorporan ambos extremos, buscando cualquier fecha
    # anterior del contrario, incluso distinta. Se continúa hasta 2 para
    # cotejar también el uso de enteros largos en el ejecutable.
    x, z = y+2*3**w, y+3*3**w
    vistos_x, vistos_z = set(), set()
    primero, grande = None, False
    for q in range(4097):
        vistos_x.add(x)
        vistos_z.add(z)
        grande |= max(x, z) >= MODULO
        if primero is None and (x in vistos_z or z in vistos_x):
            primero = q
        if x == z == 2:
            return primero, grande
        if x != 2:
            x = paso(x)
        if z != 2:
            z = paso(z)
    raise ValueError((w, y, "tiempo de control agotado"))


def literal(hasta):
    anteriores = set()
    filas, fichas = {}, {}
    for d in range(hasta+1):
        grupos = {}
        for i in range(2**d):
            firma, menor = datos(d, i)
            grupo = grupos.setdefault(firma, [0, False, i, i])
            grupo[0] += 1
            grupo[1] |= menor < 2**d
            grupo[3] = i
        for (w, y), (copias, baja, minimo, maximo) in grupos.items():
            if not w or 4*3**w <= 2**d:
                exige((w, y) in anteriores or baja or not w, (d, w, y, "umbral"))
                continue
            f = filas.setdefault((d, w), dict.fromkeys(CAMPOS, 0))
            f["d"], f["w"] = d, w
            f["indices"] += copias
            f["firmas"] += 1
            if (w, y) in anteriores:
                f["anteriores"] += 1
            elif baja:
                f["bajas"] += 1
            else:
                q, amplia = relojes(w, y)
                ancho = maximo-minimo
                fichas[d, w, y] = copias, q, ancho
                f["conservadas"] += 1
                f["copias"] += copias
                f["unicas"] += copias == 1
                f["dobles"] += copias == 2
                f["triples"] += copias == 3
                f["multiples"] += copias >= 4
                for valor, campo, testigo in ((copias, "max_copias", "mas"),
                                              (ancho, "diametro", "ejemplo")):
                    if valor > f[campo] or (
                        valor == f[campo] and (not f[testigo] or y < f[testigo])
                    ):
                        f[campo], f[testigo] = valor, y
                f["amplias"] += amplia
                f["suma"] = (f["suma"]+y) % MODULO
                f["suma_q"] = (f["suma_q"]+y*q) % MODULO
                if q > f["q"]:
                    f["q"], f["primera"], f["peores"] = q, y, 1
                elif q == f["q"]:
                    f["primera"] = min(f["primera"], y)
                    f["peores"] += 1
        anteriores.update(grupos)
    return filas, fichas


def lee(texto):
    resumen, fichas = [], {}
    for linea in texto.splitlines():
        if linea.startswith("F "):
            d, w, y, n, q, ancho = map(int, linea.split()[1:])
            exige((d, w, y) not in fichas, ("ficha doble", d, w, y))
            fichas[d, w, y] = n, q, ancho
        else:
            resumen.append(linea)
    tabla = csv.DictReader(io.StringIO("\n".join(resumen)))
    exige(tabla.fieldnames == CAMPOS, "columnas de entrada")
    filas = {}
    for fila in tabla:
        f = {k: int(v) for k, v in fila.items()}
        clave = (f["d"], f["w"])
        exige(clave not in filas, ("fila repetida", clave))
        filas[clave] = f
    return filas, fichas


def compara(a, b):
    exige(a.keys() == b.keys(), list(a.keys() ^ b.keys())[:5])
    for k in a:
        exige(a[k] == b[k], (k, a[k], b[k]))


def prueba(programa, hasta):
    exige(1 <= hasta <= 20, "La comparación directa usa 1 a 20 pisos")
    a, b = literal(hasta)
    for hilos, tritos in ((1, 1), (3, 0), (2, 6)):
        t = subprocess.check_output(
            [str(programa.resolve()), "0", str(hasta), str(hilos), str(tritos), "1"],
            text=True
        )
        c, e = lee(t)
        compara(a, c)
        compara(b, e)
        print(f"Pisos 0–{hasta}, {hilos} hilos, {tritos} tritos, "
              f"{len(a)} filas y {len(b)} preguntas idénticas")


def indices(d, w, y):
    # Se deshace un paso de T y se retira el bit alto de i. No se emplea
    # ni la partición por residuos ni la suma de los sufijos del ejecutable.
    if not 0 <= w <= d or not 0 <= y < 3**w:
        return
    if w == 0:
        yield 0
        return
    if y % 3 == 0:
        return
    padres = [(w, 2*y)]
    if y % 3 == 2:
        padres.append((w-1, (2*y-1)//3))
    for peso, z in padres:
        b, anterior = divmod(z, 3**peso)
        for i in indices(d-1, peso, anterior):
            yield i + b*2**(d-1)


def verifica(f):
    d, w = f["d"], f["w"]
    n = f["conservadas"]
    exige(all(v >= 0 for v in f.values()), (d, w, "signo"))
    exige(f["indices"] == math.comb(d, w), (d, w, "binomial"))
    exige(f["firmas"] == f["anteriores"]+f["bajas"]+n, (d, w, "partición"))
    exige(f["firmas"] <= f["indices"], (d, w, "deduplicación"))
    exige(f["unicas"] <= n <= f["copias"] <= f["indices"], (d, w, "copias"))
    exige(f["copias"] >= 2*n-f["unicas"], (d, w, "mínimo de copias"))
    exige(f["copias"] <= f["max_copias"]*n, (d, w, "máximo de copias"))
    exige(max(f["suma"], f["suma_q"]) < MODULO, (d, w, "sumas"))
    exige(f["amplias"] <= n, (d, w, "uso de ampliados"))
    if not n:
        exige(not any(f[k] for k in CAMPOS[6:]), (d, w, "vacía"))
        return
    y = f["primera"]
    exige(1 <= f["peores"] <= n, (d, w, "multiplicidad del máximo"))
    q, amplia = relojes(w, y)
    exige(f["q"] == q and f["amplias"] >= amplia, (d, w, "plazo del máximo"))
    exige(f["unicas"]+f["dobles"]+f["triples"]+f["multiples"] == n, (d, w, "clases"))
    simples = f["unicas"] + 2*f["dobles"] + 3*f["triples"]
    exige(4*f["multiples"] <= f["copias"]-simples <= f["max_copias"]*f["multiples"],
          (d, w, "total de copias"))
    exige(2*(f["max_copias"]-1) <= f["diametro"] <= max(0, w-2),
          (d, w, "diámetro de R1216"))
    exige(f["max_copias"] <= max(1, w//2), (d, w, "cantidad de R1217"))
    for y in {f["primera"], f["mas"], f["ejemplo"]}:
        copias = sorted(indices(d, w, y))
        exige(0 < len(copias) <= f["max_copias"], (d, w, y, copias))
        ancho = copias[-1]-copias[0]
        exige(ancho <= f["diametro"], (d, w, y, "ancho"))
        if y == f["mas"]:
            exige(len(copias) == f["max_copias"], (d, w, y, "máximo de copias"))
        if y == f["ejemplo"]:
            exige(ancho == f["diametro"], (d, w, y, "diámetro de ejemplo"))
        for i in copias:
            firma, menor = datos(d, i)
            exige(firma == (w, y) and i % 2 and menor >= 2**d, (d, w, y, i))
            exige(0 <= 2**d*y//3**w-i < w, (d, w, y, i, "ventana de R1216"))


def controla(ruta, hasta, salida):
    exige(1 <= hasta <= 38, "Altura no admitida")
    filas, fichas = lee(ruta.read_text(encoding="ascii"))
    claves = [(d, w) for d in range(1, hasta+1) for w in range(1, d+1)
              if 4*3**w > 2**d]
    exige(not fichas and list(filas) == claves, "Cobertura de pisos y pesos")
    acumuladas = maximo = 0
    salida_csv = io.StringIO()
    escritor = csv.writer(salida_csv, lineterminator="\n")
    escritor.writerow(("d", "columnas", "candidatas", "nuevas", "acumuladas", "copias",
                       "unicas", "max_copias", "q", "q_acumulado", "w", "y", "amplias",
                       "dobles", "triples", "multiples", "diametro", "w_distancia", "y_distancia"))
    for d in range(1, hasta+1):
        pesos = [f for f in filas.values() if f["d"] == d]
        for f in pesos:
            verifica(f)

        def suma(campo):
            return sum(f[campo] for f in pesos)

        peor = max(pesos, key=lambda f: f["q"])
        lejanas = max(pesos, key=lambda f: f["diametro"])
        nuevas = suma("conservadas")
        acumuladas += nuevas
        maximo = max(peor["q"], maximo)
        exige(acumuladas**20 <= 3**20*2**(19*d), (d, "cota de R1191"))
        escritor.writerow((d, 2**d-1, suma("indices"), nuevas, acumuladas,
                           suma("copias"), suma("unicas"), max(f["max_copias"] for f in pesos),
                           peor["q"], maximo, peor["w"], peor["primera"], suma("amplias"),
                           suma("dobles"), suma("triples"), suma("multiples"),
                           lejanas["diametro"], lejanas["w"], lejanas["ejemplo"]))
    if salida:
        with salida.open("x", encoding="ascii", newline="") as archivo:
            archivo.write(salida_csv.getvalue())
    print(f"Hasta {hasta}, {len(filas)} pesos revisados, {acumuladas} preguntas, plazo {maximo}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    modo = p.add_mutually_exclusive_group(required=True)
    modo.add_argument("--ejecutable", type=Path)
    modo.add_argument("--tabla", type=Path)
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--salida", type=Path)
    a = p.parse_args()
    if a.ejecutable:
        exige(a.salida is None, "--salida requiere --tabla")
        prueba(a.ejecutable, a.hasta)
    else:
        controla(a.tabla, a.hasta, a.salida)


if __name__ == "__main__":
    main()
