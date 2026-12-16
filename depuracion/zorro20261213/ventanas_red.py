"""Comprobar la ventana alta hasta el primer valor pequeño de cada lado."""
import argparse
from pathlib import Path
import subprocess

from control_quince_doble import exigir, t, valores
from control_terminales import hojas, modelo


def candidatos(x, k, L, H, tope):
    a = x
    ultimo_bajo = -1
    primera = -1
    altura = 0
    lista = []
    for i in range(tope+1):
        if 2*a+1 < 9*k+2:
            return i, altura, primera, lista
        b = t(a)
        if 8*b < 9*L+2:
            ultimo_bajo = i+1
        if i >= H and i+1-ultimo_bajo >= H-8 and a % 4 == 3:
            if (b if a % 3 == 1 else 4*a) >= 9*L+2:
                if not altura:
                    altura = i+1
                if modelo(a) and hojas(b)-hojas(a):
                    if primera < 0:
                        primera = i+1
                    lista.append((i+1, b))
        a = b
    raise ArithmeticError((x, k, H, tope))


def comprobar(h, H, datos, binario, tope, salida):
    L = 2 << h
    miembros = []
    preguntas = set()
    for renglon in datos.read_text(encoding="ascii").splitlines():
        k, x, y, _, _ = map(int, renglon.split())
        for lado, plazo in enumerate((x, y)):
            if plazo == k:
                continue
            if len(miembros) % 128 == 0:
                hojas.cache_clear()
            a = valores(k)[lado]
            n, t0, t1, lista = candidatos(a, k, L, H, tope)
            miembros.append((2*k+lado, plazo, n, t0, t1, lista))
            preguntas.update(v for _, v in lista)
    exigir(all(0 < v < 2**64 for v in preguntas), (h, H))
    entrada = "".join(f"{v}\n" for v in sorted(preguntas))
    r = subprocess.run([binario, str(h), str(H)], check=True, text=True, input=entrada, capture_output=True)
    ausentes = set(map(int, r.stdout.split()))
    exigir(ausentes <= preguntas, h)
    if h == 12:
        alcanzados = set()
        for l in range(L):
            for a in valores(l):
                for _ in range(H+1):
                    alcanzados.add(a)
                    a = t(a)
        exigir(preguntas-alcanzados == ausentes, H)
    with salida.open("w", encoding="ascii", newline="\n") as f:
        for u, plazo, n, t0, t1, lista in miembros:
            t2, sitio = next(((i, v) for i, v in lista if v in ausentes), (-1, 0))
            exigir(plazo < L or t2 > H, (h, H, u))
            print(u, n, t0, t1, t2, sitio, file=f)
    print(h, H, len(miembros), len(preguntas), len(ausentes), max(a[2] for a in miembros), flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("binario", type=Path)
    p.add_argument("carpeta", type=Path)
    p.add_argument("tope", type=int)
    a = p.parse_args()
    for d in (0, 5):
        for h, H in ((12, 12), (16, 16), (20, 24), (21, 25)):
            comprobar(h, H+d, a.carpeta/f"p{h}_{d}", a.binario.resolve(), a.tope, a.carpeta/f"v{h}_{d}")


if __name__ == "__main__":
    main()
