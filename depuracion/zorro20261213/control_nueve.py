"""Unir las dos enumeraciones y comprobar testigos sin saltos afines."""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess


def exigir(test, detalle):
    if not test:
        raise ValueError(detalle)


def entrada(texto):
    filas = {}
    for linea in texto.splitlines():
        h, minimo, enlaces, mayor, k, lado, *cuentas = map(int, linea.split())
        exigir(h not in filas and minimo == max(28, 6*h//5+4), linea)
        exigir(len(cuentas) == mayor+1 and sum(cuentas) == 2**(h+1), linea)
        exigir(min(cuentas) >= 0 and cuentas[-1] > 0 and enlaces >= sum(cuentas[1:]), linea)
        filas[h] = enlaces, mayor, k, lado, cuentas
    return filas


def fechas():
    codigo = Path(__file__).with_name("DiecisieteEnlace.lean").read_text()
    lista = re.search(r"def duraciones := \[([\d,]+)\]", codigo).group(1)
    tabla = list(map(int, lista.split(",")))
    candidatas = []
    for j in range(28, 401):
        r = 0
        while 3**(r+1) < 2**j:
            r += 1
        if 2*3**r > 2**j:
            exigir(3 <= 7*j-11*r <= 30, (j, r))
            if 7*j-11*r <= 6:
                candidatas.append(j)
    exigir(candidatas == tabla, "tabla formal")
    for nombre in ("saltos_enlace.cpp", "escalera_enlace.cpp"):
        fuente = Path(__file__).with_name(nombre).read_text()
        exigir("{"+lista+"}" in fuente, nombre)
    return set(tabla)


def testigo(h, inicial, lado, permitidas, primeras):
    minimo = max(28, 6*h//5+4)
    n = 2**h

    @lru_cache(maxsize=None)
    def seguir(k, a):
        exigir(n <= k < 2*n and a in (0, 1), (k, a))
        z = (9*k+2, 81*k+20)[a]
        mejor = []
        for i in range(1, max(permitidas)+1):
            z = z//2 if z % 2 == 0 else (3*z+1)//2
            destinos = []
            for b, (pendiente, resto) in enumerate(((9, 2), (81, 20))):
                m, r = divmod(z-resto, pendiente)
                if r == 0 and 0 <= m < k:
                    destinos.append((m, b))
            if not destinos:
                continue
            if i >= minimo and i in permitidas:
                for m, b in ([min(destinos)] if primeras else destinos):
                    if m >= n:
                        cadena = [(k, a, i, m, b)]+seguir(m, b)
                        if len(cadena) > len(mejor):
                            mejor = cadena
            if primeras:
                break
        return mejor

    return seguir(inicial, lado)


def ejecutar(programa, desde, hasta, modo):
    args = [programa, str(desde), str(hasta), modo]
    return entrada(subprocess.check_output(args, text=True))


def bordes(programas, permitidas):
    for modo in ("primeras", "todas"):
        for programa in programas:
            datos = ejecutar(programa, 1, 11, modo)
            exigir(set(datos) == set(range(1, 12)), programa)
            for h, (_, mayor, _, _, histograma) in datos.items():
                cuentas = [0]*(mayor+1)
                for k in range(2**h, 2**(h+1)):
                    for a in (0, 1):
                        cuentas[len(testigo(h, k, a, permitidas, modo == "primeras"))] += 1
                exigir(cuentas == histograma, (programa, h, modo))
    for programa in programas:
        for args in (["0", "1", "todas"], ["1", "27", "todas"], ["2", "1", "todas"],
                     ["1", "1", "xxx"], ["a", "1", "primeras"]):
            exigir(subprocess.run([programa]+args, capture_output=True).returncode == 1, args)
    print("44 histogramas pequeños y diez entradas inválidas verificados")


def comparar(rutas, permitidas, modo):
    datos = entrada(rutas[0].read_text())
    exigir(datos == entrada(rutas[1].read_text()), rutas)
    exigir(set(datos) == set(range(20, 27)), "faltan franjas")
    for h, (enlaces, mayor, k, a, histograma) in datos.items():
        cadena = testigo(h, k, a, permitidas, modo == "primeras")
        exigir(len(cadena) == mayor <= 7, (h, cadena, mayor))
        if modo == "primeras":
            exigir(enlaces == sum(histograma[1:]), h)
        print(modo, h, enlaces, mayor, histograma, cadena)
    return datos


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--todas", type=Path, nargs=2, required=True)
    parser.add_argument("--primeras", type=Path, nargs=2, required=True)
    parser.add_argument("--programas", type=Path, nargs=2, required=True)
    parser.add_argument("--cruce", type=Path, required=True)
    args = parser.parse_args()
    permitidas = fechas()
    bordes([p.resolve() for p in args.programas], permitidas)
    todas = comparar(args.todas, permitidas, "todas")
    primeras = comparar(args.primeras, permitidas, "primeras")
    print("lados", sum(2**(h+1) for h in todas), "enlaces", sum(f[0] for f in todas.values()))
    with args.cruce.open("w", encoding="utf8") as salida:
        for h in sorted(todas):
            for i, serie in enumerate(("duraciones_enlace", "dos_duraciones_enlace"), 1):
                a, b = sum(primeras[h][-1][i:]), sum(todas[h][-1][i:])
                exigir(a <= b, (h, i))
                fila = dict(serie=serie, fecha="2026-12-16", indice=h, plazo=6*h//5,
                            total=2**(h+1), formula=a, copa=b, ambas=a)
                print(json.dumps(fila, separators=(",", ":")), file=salida)


if __name__ == "__main__":
    main()
