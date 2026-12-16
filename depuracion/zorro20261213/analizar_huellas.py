"""Sobre los fallos antiguos, medir cada filtro y seguir los lados sin apoyo."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

from contraste_huellas import enumerar


def exigir(condicion, detalle):
    if not condicion:
        raise ValueError(detalle)


def bordes(ejecutable):
    with tempfile.TemporaryDirectory() as carpeta:
        archivo = Path(carpeta) / "prueba"
        for h in (0, 1, 2, 4, 7, 9):
            for plazo in (0, 1, 2, 4, 8, 24, 34):
                subprocess.run([ejecutable, str(h), str(plazo), archivo], check=True)
                filas = [tuple(map(int, l.split())) for l in archivo.read_text().splitlines()]
                exigir(filas == list(enumerar(h, plazo)), (h, plazo))
        for h, plazo in (("-1", "0"), ("0", "-1"), ("22", "0"), ("0", "35"), ("1a", "0")):
            p = subprocess.run([ejecutable, h, plazo, archivo], capture_output=True)
            exigir(p.returncode == 1, (h, plazo))
    print("42 bordes y cinco entradas inválidas conformes")


def falta(a, b, cruce):
    return (a and b) or ((a or b) and not cruce)


def origen(k, lado):
    return (9*k+2, 81*k+20)[lado]


def primero(k, lado, tope):
    z = origen(k, lado)
    for i in range(tope+1):
        if z % 81 == 20 and z < 81*k+20:
            return i, (z-20)//81, 1
        if z % 9 == 2 and z < 9*k+2:
            return i, (z-2)//9, 0
        z = z//2 if z % 2 == 0 else (3*z+1)//2
    raise ValueError(("sin visita dentro del tope", k, lado, tope))


def comprobar(k, lado, pasos, m, destino):
    # Toda y_m es x_(9m+2). Dividir por 9 dos veces da ambos índices posibles.
    z = origen(k, lado)
    for i in range(pasos+1):
        p, u = divmod(z-2, 9)
        q, v = divmod(p-2, 9)
        candidatos = []
        if u == 0 and 0 <= p < k:
            candidatos.append((p, 0))
        if u == v == 0 and 0 <= q < k:
            candidatos.append((q, 1))
        if i < pasos:
            exigir(not candidatos, ("visita anterior", k, i, z))
        else:
            exigir(candidatos and min(candidatos) == (m, destino), (k, i, z))
            exigir(z == origen(m, destino), (k, i, m))
        z = (z >> 1) + (z+1 if z & 1 else 0)


def registro(serie, h, plazo, total, formula, copa, ambas):
    return dict(serie=serie, fecha="2026-12-16", indice=h, plazo=plazo,
                total=total, formula=formula, copa=copa, ambas=ambas)


def analizar(h, plazo, ruta, tope):
    n = 2**h
    anterior = n-1
    cuentas = [0]*6
    tipos, enlaces, longitudes = Counter(), Counter(), Counter()
    red, dobles = {}, []
    maximo, total, cruce = (0,), 0, 0
    with ruta.open(encoding="ascii") as entrada:
        for linea in entrada:
            k, a, b, d, cx, cy, u, v, c = map(int, linea.split())
            exigir(anterior < k < 2*n and falta(a, b, d), linea)
            anterior = k
            exigir(all(t in (0, 1) for t in (a, b, d, cx, cy, c)), linea)
            exigir(0 <= u <= 4 and 0 <= v <= 4 and a == (u > 0) and b == (v > 0), linea)
            exigir(d <= c and (not cx or u == 1) and (not cy or v == 1), linea)
            pruebas = [(a, b, d), (a-cx, b-cy, d), (u > 1, v > 1, d),
                       (u > 2, v > 2, d), (u == 4, v == 4, d), (u == 4, v == 4, c)]
            valores = [falta(*prueba) for prueba in pruebas]
            exigir(valores == sorted(valores, reverse=True), linea)
            cuentas = [s+t for s, t in zip(cuentas, valores)]
            if not valores[-1]:
                continue
            exigir(k % 16 != 12 or plazo < 4, linea)
            tipos[u == 4, v == 4, c] += 1
            if u == v == 4:
                dobles.append((k, primero(k, 0, tope)[0], primero(k, 1, tope)[0]))
            for lado, grado in enumerate((u, v)):
                if grado != 4:
                    continue
                i, m, t = primero(k, lado, tope)
                comprobar(k, lado, i, m, t)
                exigir(plazo < i and m < k, (k, lado, m))
                cola = red.get((m, t), (0, 0))
                red[k, lado] = (cola[0]+1, cola[1]+i)
                enlaces[lado, t] += 1
                longitudes[cola[0]+1] += 1
                cruce += int(t == 1 and cola[0] > 0)
                maximo = max(maximo, (i, k, lado, m, t))
                total = max(total, i+cola[1])
                if cola[0] >= 2:
                    print("cadena", k, lado, red[k, lado], m, t)
    exigir(len(red) == cuentas[-1]+len(dobles), "lados")
    if (h, plazo) == (20, 24):
        texto = Path(__file__).with_name("DoblesHuella.lean").read_text()
        tabla = re.findall(r"\((\d+),(\d+),(\d+)\)", texto.split("set_option")[0])
        exigir(dobles == [tuple(map(int, f)) for f in tabla], "tabla de dobles")
    print(h, plazo, "pendientes", cuentas)
    print("tipos", sorted(tipos.items()))
    print("lados", len(red), "enlaces", sorted(enlaces.items()), "longitudes", sorted(longitudes.items()))
    print("máximo de primer enlace", maximo, "máximo acumulado", total)
    return [registro("huellas_anteriores", h, plazo, n, n-cuentas[0], n-cuentas[-1], n-cuentas[0]),
            registro("destinos_huellas", h, plazo, len(red), enlaces[0, 1]+enlaces[1, 1],
                     len(red)-longitudes[1], cruce)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--caso", nargs=3, action="append", required=True, metavar=("H_BIN", "PLAZO", "RUTA"))
    parser.add_argument("--tope", type=int, required=True)
    parser.add_argument("--bordes", type=Path)
    parser.add_argument("--cruce", type=Path, required=True)
    args = parser.parse_args()
    if args.bordes:
        bordes(args.bordes.resolve())
    filas = []
    for h, plazo, ruta in args.caso:
        filas.extend(analizar(int(h), int(plazo), Path(ruta), args.tope))
    with args.cruce.open("w", encoding="utf8") as salida:
        for fila in filas:
            print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=salida)


if __name__ == "__main__":
    main()
