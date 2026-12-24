"""La trayectoria doble de T y la tabla de visitas en un único instante.

M es el largo de la comparación de pesos. El plazo del rival es H=M+1.
El ensayo con j=6 sirve de control positivo y queda fuera del criterio.
En los largos menores se examina además el rectángulo de relojes real.
"""

import argparse
import csv
from pathlib import Path


def exigir(ok, *datos):
    if not ok:
        raise ArithmeticError(datos)


def siguiente(x):
    return (3*x+1)//2 if x % 2 else x//2


def visita(x, largo):
    peso = 0
    for _ in range(largo):
        peso += x % 2
        x = siguiente(x)
    return x, peso


def minimos(m):
    pesos = [0]
    q = 1
    for i in range(1, m+1):
        if q < 2**i:
            q *= 3
            pesos.append(pesos[-1]+1)
        else:
            pesos.append(pesos[-1])
    return pesos


def centro(m):
    a = minimos(m+1)
    f = [0]+[w-1 for w in a[1:]]
    metas = [f[m]-f[m-j] for j in range(m+1)]
    metas.extend(f[m]+a[j] for j in range(1, m+1))
    origen = x = 0
    for i in range(2*m):
        if x % 2 != metas[i+1]-metas[i]:
            origen += 2**i
            x += 3**metas[i]
        x = siguiente(x)
    # Reconstrucción literal desde el origen, sin correcciones por bits.
    camino = [origen]
    cuenta = 0
    for i in range(2*m):
        cuenta += camino[-1] % 2
        exigir(cuenta == metas[i+1], "peso", m, i+1)
        camino.append(siguiente(camino[-1]))
    exigir(camino[-1] == x, "centro", m)
    return a, f, camino


def borde(h, f):
    # Mismo cociente de separación que en las dos ramas de R1591.
    coeficiente = 1
    for i in range(1, h+1):
        bajo = 3**f[i]
        alto = 3*bajo
        dos = 2**i
        coeficiente = max(coeficiente, (dos-1)//(dos-bajo), (alto-1)//(alto-dos))
    return h*coeficiente//3


def real(m):
    """Busca por fuerza bruta todas las llegadas, incluso las más lentas."""
    h = m+1
    _, f, camino = centro(h+1)
    modulo = 2**m*3**f[h+1]
    r = camino[h+1] % modulo
    minimo = borde(h, f)
    n = r+modulo*max(0, (minimo-r)//modulo+1)
    exigir(n > minimo, "origen", m)
    objetivos = {visita(n, i)[0] for i in range(m+1)}
    for x in range(n):
        z = x
        for k in range(h+1):
            exigir(z not in objetivos, "reunión", n, x, k, z)
            z = siguiente(z)
    return n


def tabla(m, directo):
    a, f, camino = centro(m)
    filas = casillas = controles = 0
    distancias = range(4, (3*m)//8+1, 6)
    for i in range(m+1):
        if 2*3**a[i+1] > 3*2**(i+1):
            continue
        filas += 1
        z = camino[m-i] % (2**m)
        referencia = visita(z, m)
        exigir(referencia[1] == f[i]+a[m-i], "peso final", m, i)
        for j in distancias:
            casillas += 1
            exigir(visita(z+j, m) != referencia, "casilla", m, i, j, z)
        control = visita(z+6, m) == referencia
        previsto = (m >= 33 and 1024*3**f[i] <= 729*2**i and
                    177147*2**i < 262144*3**f[i])
        exigir(control == previsto, "control a distancia seis", m, i, z)
        controles += int(control)
        if m == 33 and control:
            print("control M, i, z, destino y peso", m, i, z, *referencia)
    n = real(m) if m <= directo else ""
    return m, m+1, filas, len(distancias), casillas, controles, n


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--largos", nargs="+", type=int, required=True)
    p.add_argument("--directo", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    if min(a.largos) < 0 or a.directo < 0:
        p.error("Se requieren largos y límite directo no negativos")
    datos = []
    for m in a.largos:
        datos.append(tabla(m, a.directo))
        print(*datos[-1])
    with a.salida.open("w", encoding="utf-8", newline="") as f:
        salida = csv.writer(f, lineterminator="\n")
        salida.writerow(("largo", "plazo_rival", "filas", "distancias", "casillas",
                         "reuniones_a_seis", "origen_del_barrido_directo"))
        salida.writerows(datos)


if __name__ == "__main__":
    principal()
