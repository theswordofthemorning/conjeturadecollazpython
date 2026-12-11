"""Enumera todas las preimágenes enteras con reloj y peso fijados."""
import argparse


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def origenes(y, j, s):
    if s == 0:
        return [y << j]
    if s > j:
        return []
    candidatos = origenes(2*y, j-1, s)
    padre, resto = divmod(2*y-1, 3)
    if resto == 0:
        candidatos += origenes(padre, j-1, s-1)
    return candidatos


def comprobar(t, u):
    for fase in (5, 7, 10):
        inicio = (u << t)-fase
        for x in (inicio, -fase):
            y, s = x, 0
            for j in range(t+1):
                esperados = [x, x+1] if fase == 10 and j >= 5 else [x]
                assert sorted(origenes(y, j, s)) == esperados
                if x > 0 and fase == 5:
                    assert y >= x
                s += y%2
                y = paso(y)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", required=True, type=int)
    p.add_argument("--cocientes", required=True, nargs="+", type=int)
    args = p.parse_args()
    if args.hasta < 1 or min(args.cocientes) < 6:
        p.error("Se requiere hasta≥1 y cocientes≥6 para probar enteros positivos ya en t=1.")
    for t in range(1, args.hasta+1):
        for u in args.cocientes:
            comprobar(t, u)
    print(f"Árboles inversos completos para 1≤t≤{args.hasta}, cocientes {args.cocientes}, "
          "tres fases, modelos con signo y todos los horizontes desde cero.")
    print("Único segundo origen: x+1 en la fase −10 desde j=5.")
