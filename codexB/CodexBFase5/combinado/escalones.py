"""Más de dos reglas al cambiar de centro dentro de los mismos padres.

La búsqueda de candidatos por anchura limitada es heurística. Sólo se
guarda como frontera cuando cada regla funciona y el cálculo en ambos
sentidos excluye los puntos inmediatamente inferiores. Se registran
también dos controles del procedimiento de construcción.
"""

import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path
import runpy


AQUI = Path(__file__).resolve().parent
D, N, C, F = [runpy.run_path(str(AQUI/(s+".py"))) for s in
              ("destino", "negativos", "centros", "contraste_frontera")]

TRES = [(196935, 20000), (176799, 20001), (77439, 20005),
        (216091, 20005), (466075, 20006)]
CONSTRUCCION = [
    # origen, bits fijos, fechas de las nuevas reglas, anchura
    (11796676935, 24, [23, 21, 20, 19, 17, 16], 32),
    (164876116421311, 617, [36, 35, 33, 32, 31, 16], 512),
    (13179928405231, 688, [35, 34, 33, 27, 8], 128),
]


def exigir(condicion, contexto):
    if not condicion:
        raise ValueError(contexto)


def insertar(x, d, U, bits, ancho):
    """Llegar al destino por la otra entrada. Continuar en la inversión
    conservando como mucho ancho posiciones, consumir los tritos fijados
    y añadir una racha impar hasta que el socio tenga menor pendiente.
    """
    v, pesos = F["pasos"](x, d)
    W = pesos[-1]
    candidatos = [(0, v[d])]
    for i in range(1, W+U+1):
        lista = []
        for k, t in candidatos:
            if t%3 == 0:
                continue
            for a in range(3-t%3, 10, 2):
                if i == 1 and (a == 1) == bool(v[d-1]%2):
                    continue
                n = (t*2**a-1)//3
                if i < W+U and n%3 == 0:
                    continue
                if (3**W << (k+a)) < (3**i << d):
                    continue
                lista.append((k+a, n))
        candidatos = sorted(lista)[:ancho]
    exigir(candidatos, ("sin camino", x, d))
    k, c = candidatos[0]
    m = 0
    while 2**(k+m) > 2**d*3**(m+U):
        m += 1
    exigir(m > 0, ("sin alza ternaria", d))
    A = 2**bits*3**U
    B = 2**(bits-d+k)
    q = (-(c+1)*pow(B, -1, 3**m)) % 3**m
    X = x+A*q
    Y = ((c+1+B*q)//3**m << m)-1
    a, p = F["pasos"](Y, k+m)
    z, w = F["pasos"](X, d)
    exigir(0 < Y < X and a[-1] == z[-1] and p[-1]-w[-1] == U+m, ("paso", X))
    return X, U+m, dict(d=d, k=k+m, q=str(q), m=m)


def construir(x, bits, fechas, ancho):
    U = 2
    recorrido = []
    for d in fechas:
        x, U, res = insertar(x, d, U, bits, ancho)
        recorrido.append(res)
    return x, recorrido


def regla(x, punto):
    d, k, y, w, p = punto
    J, b = max(d, 16), max(p-w-2, 0)
    A = 2**J*3**(b+2)
    B = 2**(J-d+k)*3**(b+2+w-p)
    exigir(0 < B <= A and 0 < y < x, ("orden", x, punto))
    # El verificador calcula tanto la ordenada como la pendiente
    # con divisiones paso a paso para cada una de las dos trayectorias.
    def tramo(n, s, reloj):
        impares = 0
        for _ in range(reloj):
            exigir(s%2 == 0, ("paridades", n, s))
            if n%2:
                n = 3*n+1
                s *= 3
                impares += 1
            n //= 2
            s //= 2
        return n, s, impares
    z, a, u = tramo(x, A, d)
    v, c, t = tramo(y, B, k)
    exigir((z, a, u, p) == (v, c, w, t), ("identidad", x, punto))
    return dict(D=J, b=b, y=str(y), d=d, k=k, w=w, p=p)


def perfil(x, datos, bloques, otro):
    es, opciones = D["calcula"](x, 721, 1024, datos)
    fr = []
    for s in sorted(opciones, key=lambda s: (max(16, s[0]), D["nivel"](s), s)):
        if not fr or D["nivel"](s) < D["nivel"](fr[-1]):
            fr.append(s)
    pedir = list(N["solicitar"]("frontera", x, None, fr))
    exigir(fr[0][0] <= 16 and D["nivel"](fr[-1]) == 0, ("extremos", x))
    lista = [regla(x, f) for f in fr]
    cortes = []
    for J, b, t in pedir:
        X, a, previas = N["buscar"](x, J, b, t, datos, 32)
        res = C["cuenta"](X, bloques, 14, 7, J)
        c = dict(J=J, b=b, X=str(X), a=a, intentos=previas, **res)
        cortes.append(c)
        F["verifica_centros"](X, J, res, otro, admitir_centros=True)
        exigir(Fraction(int(res["margen_n"]), int(res["margen_d"])) > Fraction(1, 8), X)
    exigir(len(cortes) == len(lista)-1, ("número de cortes", x))
    for izquierda, derecha, c in zip(lista, lista[1:], cortes):
        exigir(izquierda["D"] < derecha["D"] and izquierda["b"] > derecha["b"],
               ("dominancia", x))
        J, b = derecha["D"]-1, izquierda["b"]-1
        exigir((J, b) == (c["J"], c["b"]) and 0 <= b <= 187, ("frontera", x))
        exigir(int(c["X"]) == x+c["a"]*2**J*3**(2+b), ("casilla", x))
    return dict(x=str(x), perfil=lista, cortes=cortes,
                esquinas=[[d, k, str(y), w, p] for d, k, y, w, p in es])


def generar(padres, salida):
    base = {int(l.split()[0]) for l in padres.read_text(encoding="utf-8").splitlines()}
    datos = D["tabla"]()
    bloques, otro = C["bloques"](14), (13, *F["lecturas"](13))
    medidas = {}
    for r, t in TRES:
        obj = perfil(r+589824*t, datos, bloques, otro)
        exigir(len(obj["perfil"]) == 3, ("tres", r))
        medidas[r] = [(14, "tres", "exacto", obj)]
    for x, bits, fechas, ancho in CONSTRUCCION:
        X, recorrido = construir(x, bits, fechas, ancho)
        obj = perfil(X, datos, bloques, otro)
        obj.update(base=x, bits=bits, recorrido=recorrido, ancho=ancho)
        r = X%589824
        n = len(obj["perfil"])
        estado = "completo" if n == len(fechas)+1 else "solapado"
        medidas.setdefault(r, []).append((14, "insertadas", estado, obj))
        print(r, "bits", X.bit_length(), "estado", estado, "perfil",
              [(f["D"], f["b"]) for f in obj["perfil"]])
        if r in (196935, 191167):
            exigir(n == 7, "siete")
    exigir(medidas.keys() <= base, "padres")
    with salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", compresslevel=6, mtime=0) as archivo:
            for r, consultas in sorted(medidas.items()):
                fila = [f"P{r}", r, "padre", consultas]
                archivo.write((json.dumps(fila, separators=(",", ":"))+"\n").encode())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    args = p.parse_args()
    generar(args.padres, args.salida)
