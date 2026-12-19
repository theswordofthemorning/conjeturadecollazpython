"""Tabla entera para las visitas con tiempo acotado y primera entrada."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

TRITS = 3**7
U = 10**7
A = 24082246
B = 17411012
W = 10**6
COEF = [0]+[A*U**e//B**e for e in range(1, 13)]


def opciones(x, c):
    for e in range(1, 13):
        if c+e >= 2:
            y, resto = divmod((x << e)-1, 3)
            if not resto and y % 3:
                yield COEF[e], min(7, c+e-2)*TRITS+y % TRITS


def pesos(pasos):
    # El octavo trit se elige en común para todos los hijos.
    indices = [(c*TRITS+i, [list(opciones(x, c)) for x in (i, i+TRITS, i+2*TRITS)])
               for c in range(8) for i in range(TRITS) if i % 3]
    w = [W]*(8*TRITS)
    for _ in range(pasos):
        nuevo = [0]*len(w)
        for i, filas in indices:
            nuevo[i] = min(sum(a*w[b] for a, b in fila) for fila in filas)
        total = max(nuevo)
        w = [(q*W+total//2)//total for q in nuevo]
    return w


def comprueba(w):
    assert A**5 <= 81*U**5 and 16*U**5 <= B**5
    assert all(COEF[e]*B**e <= A*U**e for e in range(1, 13))
    assert max(w) <= W
    minimo = min(s for i, s in enumerate(w) if i % 3)
    assert 56*minimo >= W
    filas, margen = 0, U
    for x in range(3*TRITS):
        if not x % 3:
            continue
        for c in range(8):
            inicial = w[c*TRITS+x % TRITS]
            n, suma = 0, 0
            for e in range(max(1, 2-c), 13):
                z = 2**e*x
                if z % 9 not in (4, 7):
                    continue
                hijo = ((z % (3*TRITS))-1)//3
                suma += COEF[e]*w[min(c+e-2, 7)*TRITS+hijo]
                n += 1
            assert n <= 4 and suma >= U*inicial
            margen = min(margen, suma//inicial-U)
            filas += 1
    print("coeficientes", *COEF[1:])
    print("filas", filas, "mínimo", minimo, "máximo", max(w), "margen por 10^7", margen)


def tabla(ruta, pasos):
    w = pesos(pasos)
    comprueba(w)
    with ruta.open("w", encoding="utf-8", newline="\n") as f:
        print("/- Generado por pesos_rapidos.py. Sólo contiene datos. -/", file=f)
        print("namespace Rapidez", file=f)
        print("def fila : Nat → Nat", file=f)
        for c in range(8):
            v = 0
            for i in reversed(range(TRITS)):
                v = (v << 20) + w[TRITS*c+i]
            print(f"  | {c} => 0x{v:x}", file=f)
        print("  | _ => 0", file=f)
        print("def coef : Nat → Nat", file=f)
        for e in range(1, 13):
            print(f"  | {e} => {COEF[e]}", file=f)
        print("  | _ => 0", file=f)
        print("end Rapidez", file=f)
    print(sha256(ruta.read_bytes()).hexdigest(), ruta.name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--salida", type=Path, required=True)
    p.add_argument("--pasos", type=int, required=True)
    args = p.parse_args()
    tabla(args.salida, args.pasos)
