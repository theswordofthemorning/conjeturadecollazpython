"""Ejemplos pequeños del criterio. Ejecutar con python3 -B ejemplos.py."""

from itertools import combinations


def primera_cobertura(k, h, limite):
    niveles = [{0}] + [set() for _ in range(h)]
    for d in range(1, limite + 1):
        for u in range(min(d, h), 0, -1):
            modulo = 3 ** (k + u)
            niveles[u].update((3 * c + 2 ** (d - 1)) % modulo for c in niveles[u - 1])
        if len(niveles[h]) == 2 * 3 ** (k + h - 1):
            return d
    raise ValueError("No se ha alcanzado la cobertura")


def comprobar_posiciones(k, h, plazo):
    # Segundo cálculo de cada umbral sin la recurrencia.
    modulo = 3 ** (k + h)
    unidades = {x for x in range(modulo) if x % 3}
    for d in (plazo - 1, plazo):
        cubiertas = set()
        for posiciones in combinations(range(d), h):
            c = sum(3 ** (h - 1 - l) * 2**e for l, e in enumerate(posiciones))
            cubiertas.add(c % modulo)
        if (cubiertas == unidades) != (d == plazo):
            raise ArithmeticError("No concuerdan los dos cálculos de posiciones")


def origenes(y, pasos, peso):
    # Inversión literal de T sin fórmulas para las correcciones.
    if peso == 0:
        yield y << pasos
        return
    if peso < pasos:
        yield from origenes(2 * y, pasos - 1, peso)
    if y % 3 == 2:
        yield from origenes((2 * y - 1) // 3, pasos - 1, peso - 1)


def todas_las_clases(j, k, peso, d):
    modulo = 2**j * 3**k
    for y in range(1, 3 ** (k + peso)):
        if y % 3:
            clases = {x % modulo for x in origenes(y, d, peso)}
            if len(clases) != modulo:
                return False
    return True


def ejemplo(j, k, extra, limite):
    peso = j + extra
    fechas = []
    for p in range(j + 1):
        h = peso - p
        plazo = primera_cobertura(k + p, h, limite)
        comprobar_posiciones(k + p, h, plazo)
        fechas.append(plazo)
    fecha = j + max(fechas)
    for d in (fecha - 1, fecha):
        if todas_las_clases(j, k, peso, d) != (d == fecha):
            raise ArithmeticError("No concuerda la inversión directa")
    print(f"M={2**j * 3**k} w={peso} umbrales D={fechas} d={fecha}")


if __name__ == "__main__":
    for parametros in ((1, 0), (2, 1)):
        for exceso in (1, 2):
            ejemplo(*parametros, exceso, limite=60)
    for pasos, esperados in [(31, []), (32, [2757261539])]:
        hallados = [x for x in origenes(52, pasos, 4) if x % 12 == 11]
        if hallados != esperados:
            raise ArithmeticError("Falló la inversión del ejemplo ilustrado")
    x = 2757261539
    impares = []
    for paso in range(32):
        if x % 2:
            impares.append(paso)
            x = 3 * x + 1
        x //= 2
    if impares != [0, 1, 14, 16] or x != 52:
        raise ArithmeticError("Falló la trayectoria del ejemplo ilustrado")
    print(f"M=12 r=11 y={x} d=32 odd departures={impares}")
