"""Verificación por niveles desde la base 88 y reproducción directa de cada testigo."""
import argparse
import json
from pathlib import Path


def exigir(p, dato):
    if not p:
        raise ValueError(dato)


def final(x):
    impar = x+1
    potencia = 1
    while not impar % 2:
        impar //= 2
        potencia *= 2
    return impar*pow(3, potencia.bit_length()-1) % 4, potencia


def recorrer(fila):
    w = fila["inferior"]
    t, j, l = w["t"], w["j"], w["indice"]
    m = 88+4*3**(fila["exponente"]-1)*t
    exigir(t > 0 and l >= 0 and 9*l+2 < 8*m and 0 <= j <= fila["plazo"], fila)
    exigir(w["lado"] in ("x", "y"), fila)
    a = 9*l+2 if w["lado"] == "x" else 81*l+20
    for _ in range(j):
        a = (3*a+1)//2 if a % 2 else a//2
    for op in w["bajadas"]:
        if op == "D":
            exigir(a > 1 and a % 4 == 1, (a, op))
            a = (3*a+1)//4
        elif op == "P":
            exigir(a % 2 == 0, (a, op))
            a //= 2
        elif op == "V":
            exigir(a > 1 and a % 2 and final(a)[0] == 1, (a, op))
            a //= 2
        elif op == "R":
            exigir(a % 3 == 2, (a, op))
            a = (2*a-1)//3
        else:
            raise ValueError(op)
    exigir(a == m, (a, m, w))


def valorar(v):
    for k in range(3):
        if v % 3:
            return k
        v //= 3
    return 3


def comprobar(J, e):
    # Estado (r,b,k). El valor en la base es r y la razón es 2^b / 3^k.
    votos = [0, 0, 0, 0]
    delta = 4*3**e
    limite = [3**i for i in range(J+1)]

    def guardar(dato, i):
        r, b, k = dato
        exigir(b >= 0 and k <= e, dato)
        s = (1 << (b+2))*3**(e-k)
        if (s << i) >= limite[i]*72*delta:
            exigir(((r+s+1) << i) > limite[i]*(72*(88+delta)-78), (dato, i, J))
            return False
        exigir(k < e, (dato, i, J))
        # Si la pendiente alcanza el coste objetivo, se coteja también t=1.
        for coef, resto, mod, corte in ((8, 2, 2, 704), (72, 20, 4, 6338)):
            if (r-resto) % 3**min(mod, e-k) == 0:
                exigir(s >= coef*delta and r+s >= corte+coef*delta, (dato, coef))
        a = k == e-1
        c = s < 72*delta and k+valorar(r-20) == e-1
        exigir(s >= 72*delta or k+valorar(r-20) < e, (dato, e))
        votos[0] += 1
        votos[1] += a
        votos[2] += c
        votos[3] += a and c
        return True

    # Saturar las bajadas antes de invertir el primer paso ordinario.
    frontera = {(88, 0, 0)}
    vistos = set()
    activos = set()
    while frontera:
        a, b, k = frontera.pop()
        dato = a, b, k
        if dato in vistos:
            continue
        vistos.add(dato)
        if not guardar(dato, J):
            continue
        activos.add(dato)
        f, potencia = final(a)
        exigir(2**b % potencia == 0, dato)
        frontera.add((2*a, b+1, k))
        if a % 2:
            frontera.add(((3*a+1)//2, b-1, k-1))
        if f == 3:
            frontera.add((2*a+1, b+1, k))
        if a % 3 == 1:
            frontera.add(((4*a-1)//3, b+2, k+1))
    for i in reversed(range(J)):
        nivel = set()
        for a, b, k in activos:
            nivel.add((2*a, b+1, k))
            if a % 3 == 2:
                nivel.add(((2*a-1)//3, b+1, k+1))
        activos = {d for d in nivel if guardar(d, i)}
    exigir(votos[1]+votos[2] > 0, (J, e, votos))
    return votos


def controlar(archivo, salida, tope):
    casos = [json.loads(x) for x in archivo.read_text(encoding="utf-8").splitlines()]
    exigir([x["plazo"] for x in casos] == list(range(tope+1)), archivo)
    with salida.open("w", encoding="utf-8", newline="\n") as f:
        for datos in casos:
            j, e = datos["plazo"], datos["exponente"]
            exigir(e >= 3, datos)
            recorrer(datos)
            total, a, c, ambas = comprobar(j, e)
            fila = dict(serie="exponente_ocho", fecha="2026-12-16", indice=e, plazo=j,
                        total=total, formula=a, copa=c, ambas=ambas)
            print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=f)
            print(j, e, total, a, c, ambas, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plazo", type=int)
    parser.add_argument("entrada", type=Path)
    parser.add_argument("salida", type=Path)
    args = parser.parse_args()
    controlar(args.entrada, args.salida, args.plazo)
