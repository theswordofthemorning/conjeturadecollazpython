"""Descomponer G por primeras salidas y ciclos, y contrastar cada componente."""
from argparse import ArgumentParser
from collections import Counter
from sitios import componentes


def avanzar(y):
    return (y + (2*y + 1)*(y & 1)) >> 1


def etiquetar(n, h):
    inicial = [574085 + 1594323*t for t in range(n)]
    recorte = set()
    for inicio in inicial:
        y = inicio
        for _ in range(h + 1):
            recorte.add(y)
            y = avanzar(y)
    etiqueta = {}
    fecha = {}
    minimo = {}
    pisos = {}
    salidas = set()
    for inicio in inicial:
        camino = []
        hora = {}
        y = inicio
        while y in recorte and y not in etiqueta and y not in hora:
            hora[y] = len(camino)
            camino.append(y)
            y = avanzar(y)
        if y in hora:
            z = min(camino[hora[y]:])
            retraso = None
        elif y in etiqueta:
            z = etiqueta[y]
            retraso = fecha[y]
        else:
            z = y
            salidas.add(z)
            camino.append(z)
            retraso = -1  # Al guardar z, su fecha de salida es cero.
        for x in reversed(camino):
            if retraso is not None:
                retraso += 1
            etiqueta[x] = z
            fecha[x] = retraso
            menor = (2*x-1)//3 if x % 3 == 2 else x
            minimo[z] = min(minimo.get(z, menor), menor)
            pisos[z] = min(pisos.get(z, x), x)
    assert recorte | salidas == set(etiqueta)
    assert not (recorte & salidas)
    conteo = Counter(etiqueta[x] for x in inicial)
    indices = {}
    for t, x in enumerate(inicial):
        indices.setdefault(etiqueta[x], t)
    for t, a, u, v in componentes(n, h + 1):
        z = etiqueta[inicial[t]]
        assert (indices[z], pisos[z], minimo[z]) == (a, u, v)
    # Los sitios de recorte distintos cuestan al menos un voto por h+1.
    cuenta = Counter(etiqueta[y] for y in recorte)
    for z, k in cuenta.items():
        assert k <= (h + 1) * conteo[z]
    pendientes = {z for z in conteo if minimo[z] >= 212383 + 589824*indices[z]}
    sin_salida = set(conteo) - salidas
    fechas = [fecha[x] for x in inicial if fecha[x] is not None]
    print(n, h+1, len(conteo), len(salidas), sum(conteo[z] for z in sin_salida),
          sum(j > h+1 for j in fechas), max(fechas, default=0),
          len(pendientes), sum(conteo[z] for z in pendientes),
          sum(minimo[z] == 212383 + 589824*indices[z] for z in pendientes))


if __name__ == "__main__":
    a = ArgumentParser()
    a.add_argument("--hasta", type=int, required=True)
    args = a.parse_args()
    if not 7 <= args.hasta <= 17:
        a.error("Use un exponente de 7 a 17")
    print("N L grupos salidas votos_sin_salida despues_L max_fecha pendientes votos igualdad")
    for n in (1, 2, 17, 137):
        for h in (0, 1, 9, 57, 58, 59, 136):
            etiquetar(n, h)
    for k in range(7, args.hasta + 1):
        etiquetar(2**k, 58)
