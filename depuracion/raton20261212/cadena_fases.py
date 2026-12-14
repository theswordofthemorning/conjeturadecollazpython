"""Reconstruye y certifica una cadena de enlaces de las siete fases."""

import argparse
from pathlib import Path


def paso(x):
    if x % 2:
        return (3*x+1)//2
    return x//2


def perfil(x, l, d):
    for _ in range(d):
        x = 9*x+2
    s = 2*d
    for _ in range(l):
        s += x % 2
        x = paso(x)
    return x, s


def calcular(b, l, r):
    salida = []
    for d in range(8):
        a, s = perfil(-b, l, d)
        assert a < 0
        salida.append((-a, s+r))
    return salida


def comprobar(b, l, r, valores, parametros):
    assert 0 < b < 2**l*3**r and r >= 4
    assert (4*b-1) % 81 == 0 and (4*b-1) % 3**min(9, r) != 0
    for t in parametros:
        y = 2**l*3**r*t-b
        assert y % 81 == 20 and (4*y+1) % 3**9
        for d, (z, p) in enumerate(valores):
            x, s = perfil(y, l, d)
            assert x == 3**p*t-z > 0 and p == s+r


def parentesis(pares):
    return "["+", ".join(f"({z},{p})" for z, p in pares)+"]"


def prueba(z, p, disponibles):
    q, nombre = disponibles[z]
    assert q <= p, (z, p, q)
    if p == q:
        return nombre
    return f"(alzar (q:={p}) (by decide) {nombre} (by decide))"


def generar(filas, parametros):
    cabecera = ["import CadenaFases", "", "namespace CadenaFases",
                "set_option maxRecDepth 8192", "set_option maxHeartbeats 6000000", "",
                "theorem origen68 : Enlace 9 1 68 := base 9", ""]
    disponibles = {1: (68, "origen68")}
    inversos = 0
    for i, (b, signo, r) in enumerate(filas, 1):
        l = abs(signo)
        assert l > 0
        valores = calcular(b, l, r)
        comprobar(b, l, r, valores, parametros)
        (a, u), *hijos = valores
        nombre = f"fase{i}"
        if signo < 0:
            assert len(set(hijos)) == 1
            z, p = hijos[0]
            regla = f"inverso {b} {l} {r} (c:={a}) (q:={u})"
            premisa = prueba(a, u, disponibles)
            inversos += 1
        else:
            z, p = a, u
            regla = f"paso {b} {l} {r} (ys:={parentesis(hijos)})"
            premisa = "(vacia 9)"
            for h, k in reversed(hijos):
                premisa = f"(poner {prueba(h, k, disponibles)} {premisa})"
        assert z not in disponibles or p < disponibles[z][0]
        disponibles[z] = p, nombre
        cabecera.extend([f"theorem {nombre} : Enlace 9 {z} {p} :=",
                         "  "+regla, "    (by decide) (by decide +kernel) (by decide +kernel)",
                         "    "+premisa, ""])
        print(i, b, signo, r, " ".join(f"{h}:{k}" for h, k in valores),
              "=>", f"{z}:{p}")
    exponente, nombre = disponibles[1]
    print("Filas", len(filas), "inversas", inversos, "desplazamientos", len({a for a, _, _ in filas}),
          "fases", len(disponibles), "exponente", exponente)
    cabecera.extend([f"theorem enlace_final : Enlace 9 1 {exponente} := {nombre}",
                     "#print axioms enlace_final", "end CadenaFases", ""])
    return "\n".join(cabecera)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("datos", type=Path)
    lector.add_argument("--lean", type=Path, required=True)
    lector.add_argument("--parametros", type=int, nargs="+", required=True)
    opciones = lector.parse_args()
    if min(opciones.parametros) < 1:
        lector.error("Los parámetros t deben ser positivos")
    filas = [tuple(map(int, f.split())) for f in
             opciones.datos.read_text(encoding="utf-8").splitlines()]
    opciones.lean.write_text(generar(filas, opciones.parametros), encoding="utf-8")


if __name__ == "__main__":
    main()
