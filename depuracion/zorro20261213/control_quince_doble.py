"""Control de las fechas 14 y 15 y del primer índice doble con cita en 15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from contraste_huellas import ampliar, prefijo


def exigir(condicion, dato):
    if not condicion:
        raise ValueError(dato)


def t(a):
    return a//2 if a % 2 == 0 else (3*a+1)//2


def valores(k):
    return 9*k+2, 81*k+20


def clase(i):
    f = c = par = 0
    for k in range(2**i):
        a, b = valores(k)
        p = q = 0
        for _ in range(i):
            p += a % 2
            q += b % 2
            a, b = t(a), t(b)
        cumple = k % 64 in (21, 63) or k % 512 == 303
        f += cumple
        c += a == b
        par += cumple and a == b
        exigir(a != b or p == q+2, (i, k))
    print("Residuos", i, 2**i, f, c, par)
    return registro("residuos_quince_doble", i, i, 2**i, f, c, par)


def registro(serie, i, H, total, f, c, par):
    return dict(serie=serie, fecha="2026-12-16", indice=i, plazo=H, total=total,
                formula=f, copa=c, ambas=par)


def visitante(k, a):
    if a % 81 == 20 and a < 81*k+20:
        return (a-20)//81, 1
    if a % 9 == 2 and a < 9*k+2:
        return (a-2)//9, 0
    return None


def buscar(k, H):
    # Se buscan certificados positivos. Una ausencia aquí no excluiría el apoyo.
    x, y = valores(k)
    hx, hy = (ampliar(prefijo(a, H)) for a in (x, y))
    capa = hx | hy
    for j in range(H+1):
        for a in sorted(capa):
            v = visitante(k, a)
            if v is None:
                continue
            m, lado = v
            b = a
            for _ in range(j):
                b = t(b)
            return k, H, int(b not in hx), m, lado, j, b
        if j < H:
            anterior = {2*z for z in capa} | {(2*z-1)//3 for z in capa if z % 3 == 2}
            capa = {z for z in anterior if z % 3 and (z+1)*2**(H-j-1) <= (y+1)*3**(H-j-1)}
    raise ValueError(("sin certificado", k))


def huella(a, H):
    # Segunda construcción, recursiva y sin usar ampliar ni prefijo.
    salida = set()
    pasados = set()

    def bajar(z):
        if z in pasados:
            return
        pasados.add(z)
        salida.add(z)
        m = z+1
        r = 0
        while m % 2 == 0:
            m //= 2
            r += 1
        f = m*3**r
        if f % 4 == 3:
            salida.add(2*z+1)
        if z % 2:
            salida.add(t(z))
            if z > 1 and f % 4 == 1:
                bajar(z//2)
        else:
            bajar(z//2)
        if z % 4 == 1 and z != 1:
            bajar(t(t(z)))
        if z % 3 == 2:
            bajar((2*z-1)//3)

    for _ in range(H+1):
        bajar(a)
        a = t(a)
    return salida


def certificados(ruta, generar):
    if generar:
        datos = []
        for a in range(32, 373):
            k = 30805+32768*a
            datos.append(buscar(k, 6*(k.bit_length()-1)//5))
        ruta.write_text("".join(" ".join(map(str, fila))+"\n" for fila in datos), encoding="ascii")
    datos = [tuple(map(int, fila.split())) for fila in ruta.read_text().splitlines()]
    exigir(len(datos) == 341, len(datos))
    for a, fila in enumerate(datos, 32):
        k, H, origen, l, lado, j, b = fila
        exigir(2**20 <= k == 30805+32768*a and H == 6*(k.bit_length()-1)//5, fila)
        exigir(0 <= l < k and 0 <= j <= H and {origen, lado} <= {0, 1}, fila)
        z = valores(l)[lado]
        for _ in range(j):
            z = t(z)
        exigir(b == z and z in huella(valores(k)[origen], H), fila)
    print("Testigos menores", len(datos), sorted(Counter(v[5] for v in datos).items()))
    print(sha256(ruta.read_bytes()).hexdigest(), ruta.name)


def medir(k, H, ejecutable, hilos):
    filas = []
    for modo in ("completa", "poda"):
        salida = subprocess.check_output([ejecutable, str(k), str(H), modo], text=True,
                                         env=dict(os.environ, OMP_NUM_THREADS=str(hilos)))
        filas.append(list(map(int, salida.split())))
    exigir(filas[0] == filas[1], filas)
    hx, hy = [huella(z, H) for z in valores(k)]
    exigir(filas[0][:6] == [k, H, len(hx), len(hy), len(hx & hy), min(hx | hy)], filas)
    return filas[0]


def bordes(ejecutable):
    for k in (0, 1, 2, 3, 12, 63, 127, 703, 1839, 2133):
        for H in (0, 1, 3, 15, 27, 31):
            hx, hy = [ampliar(prefijo(z, H)) for z in valores(k)]
            c = Counter()
            for l in range(k):
                v = ampliar(set().union(*(prefijo(z, H) for z in valores(l))))
                c[bool(v & hx), bool(v & hy)] += 1
            esperado = [c[1, 0], c[0, 1], c[1, 1], c[0, 0]]
            exigir(medir(k, H, ejecutable, 1)[6:] == esperado, (k, H))
    for datos in ([], ["-1", "1", "completa"], ["134217728", "1", "poda"],
                  ["1", "32", "poda"], ["1", "1", "otro"], ["1x", "1", "poda"]):
        p = subprocess.run([ejecutable, *datos], capture_output=True)
        exigir(p.returncode == 1 and not p.stdout, datos)
    print("60 bordes y seis entradas inválidas conformes")


def ejecutar(args):
    filas = [clase(14), clase(15)]
    certificados(args.testigos, args.generar)
    ejecutable = args.binario.resolve()
    bordes(ejecutable)
    k, H = 12253269, 27
    x, y = valores(k)
    for i in range(16):
        exigir((x == y) == (i == 15), (x, y, i))
        if i == 15:
            exigir(x == 198727103, x)
        x, y = t(x), t(y)
    datos = medir(k, H, ejecutable, args.hilos)
    print("Huella del índice testigo", *datos)
    exigir(datos[6:] == [0, 0, 0, k], datos)
    filas.append(registro("anteriores_quince_doble", k, H, k, datos[6]+datos[8],
                          datos[7]+datos[8], datos[8]))
    texto = "".join(json.dumps(f, separators=(",", ":"))+"\n" for f in filas)
    if args.generar:
        args.cruce.write_text(texto, encoding="ascii")
    exigir(args.cruce.read_text() == texto, args.cruce)
    print(sha256(args.cruce.read_bytes()).hexdigest(), args.cruce.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binario", type=Path)
    parser.add_argument("testigos", type=Path)
    parser.add_argument("cruce", type=Path)
    parser.add_argument("--generar", action="store_true")
    parser.add_argument("--hilos", type=int, required=True)
    opciones = parser.parse_args()
    if opciones.hilos < 1:
        parser.error("se requiere un número positivo de hilos")
    ejecutar(opciones)
