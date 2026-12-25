"""Construcción a 1024 tritos. Una igualdad en fecha propia uno por padre.

Se parte del último corte de cada fila de la frontera. La tabla de
cinco tritos se construye por relajación y se verifica antes de usarla.
Los pasos y pesos del rival se calculan sin recurrir a la identidad del
origen. En el fichero se guarda el parámetro q, la pareja, sus relojes
y exponentes. Los enteros grandes se escriben como texto decimal.
"""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
NEG = runpy.run_path(str(AQUI/"negativos.py"))
DESTINO = NEG["MOTOR"]
U = 390
RETRASO = 618
P = U+1
M = (8*P+56)//5
V = U+M


def exigir(prueba, mensaje):
    if not prueba:
        raise ValueError(mensaje)


def acciones(r):
    for a in range(1, 7):
        c, resto = divmod((r << a)-1, 3)
        if resto == 0 and c%3:
            yield a, c


def tabla():
    h = [0]*81
    for _ in range(30):
        nueva = h[:]
        for r in range(243):
            if r%3:
                coste = min(2*a+h[c%81]-5 for a, c in acciones(r))
                nueva[r%81] = max(nueva[r%81], coste)
        if nueva == h:
            break
        h = nueva
    exigir(max(h) == 10, "potencial")
    regla = [0]*243
    for r in range(243):
        if r%3:
            regla[r] = next(a for a, c in acciones(r) if 2*a+h[c%81] <= 5+h[r%81])
    return h, regla


def codifica(numeros):
    return hex(sum(n << (4*i) for i, n in enumerate(numeros)))


def leer_ultimos(ruta):
    prev = {}
    with gzip.open(ruta, "rt", encoding="utf-8") as f:
        for linea in f:
            r, x, J, *_ = json.loads(linea)
            exigir(J > prev.get(r, (0, 15))[1], ("desorden", r, J))
            prev[r] = int(x), J
    exigir(len(prev) == 6800, "Número de padres")
    return prev


def construir(x, J, h, regla):
    y = (3*x+1)//2
    k = 0
    for _ in range(P):
        a = regla[y%243]
        c, z = divmod((y << a)-1, 3)
        exigir(not z and a and c%3 and 2*a+h[c%81] <= 5+h[y%81], ("tabla", y))
        k += a
        y = c
    exigir(2*k <= 5*P+10, ("largo", k))
    B = 2**(J-1+k)
    q = (-(y+1)*pow(B, -1, 3**M)) % (3**M)
    X = x+q*2**J*3**U
    b, resto = divmod(y+1+B*q, 3**M)
    Y = (b << M)-1
    K = k+M
    exigir(not resto and 0 < Y < X and 2**(K+1) < 3**(P+M), ("orden", x))
    exigir(1+RETRASO < K <= 1618, ("rival", x, K))
    return dict(q=str(q), X=str(X), Y=str(Y), J=J, U=U, V=V, d=1, k=K, w=1, p=P+M,
                exp_paso_y=J-1+K)


def generar(fuente, salida):
    exigir(U+M == 1026 and 2**RETRASO < 3**U < 2**(RETRASO+1), "tritos")
    h, regla = tabla()
    print("Potencial", codifica(h))
    print("Regla", codifica(regla))
    ultimos = leer_ultimos(fuente)
    tope = max(j for _, j in ultimos.values())+RETRASO
    borde = DESTINO["borde"](tope)
    exigir(min(x for x, _ in ultimos.values()) > borde, "rango")
    print("Tope", tope, "borde", borde)
    datos = DESTINO["tabla"]()
    k = Counter()
    with salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", compresslevel=6, mtime=0) as archivo:
            for i, (r, (x, J)) in enumerate(sorted(ultimos.items()), 1):
                exigir(x%589824 == r and x%2 and J >= 16, ("origen", r))
                exigir(NEG["visita"](x, J, J+RETRASO, datos) is None, ("visita temprana", x, J))
                g = construir(x, J, h, regla)
                k[g["k"]] += 1
                res = [(13, "veto618", "libre", dict(corte=str(x), J=J, hasta=J+RETRASO)),
                       (14, "tabla243", "identidad", g)]
                fila = [f"P{r}", r, "padre", res]
                archivo.write((json.dumps(fila, separators=(",", ":"))+"\n").encode())
                if i%1000 == 0:
                    print("Verificados", i, flush=True)
    print("Identidades", sum(k.values()), "extremos de reloj rival", min(k), max(k))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fuente", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    args = p.parse_args()
    generar(args.fuente, args.salida)
