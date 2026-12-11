"""Valida el grafo por parejas físicas y reconstruye todas las capas de tiempo."""

import argparse
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np


def comprobar_grafo(tabla, nivel_maximo, radio, normal):
    potencias = np.array([3**s for s in range(nivel_maximo + 2)], dtype=np.int64)
    tamano = len(tabla)
    interior = np.empty(tamano, dtype=bool)
    assert tuple(tabla[0, :2]) == (2, -1) and tuple(tabla[1, :2]) == (2, 1)
    for inicio in range(0, tamano, 200000):
        trozo = tabla[inicio:inicio + 200000]
        s, d = trozo[:, 0].astype(np.int64), trozo[:, 1].astype(np.int64)
        assert np.all((0 <= s) & (s <= nivel_maximo + 1))
        assert np.all((s != 0) | (d >= 0))
        assert np.all(np.abs(d) <= 769 * potencias[s])
        dentro = (s <= nivel_maximo) & (np.abs(d) <= radio) & (np.abs(d) <= normal * potencias[s])
        interior[inicio:inicio + len(s)] = dentro
        usados = trozo[:, 2] != -1
        assert np.array_equal(usados, trozo[:, 3] != -1)
        assert np.all(dentro[usados])
        s, d = s[usados], d[usados]
        for x in (0, 1):
            ids = trozo[usados, 2 + x]
            assert np.all((0 <= ids) & (ids < tamano))
            y = potencias[s] * x + d
            siguiente_x = (0, 2)[x]
            siguiente_y = np.where(y % 2 == 0, y // 2, (3*y + 1) // 2)
            diferencia = s + y % 2 - x
            nivel = np.abs(diferencia)
            a = np.where(diferencia < 0, siguiente_y, siguiente_x)
            b = np.where(diferencia < 0, siguiente_x, siguiente_y)
            distancia = b - potencias[nivel] * a
            distancia = np.where(nivel == 0, np.abs(distancia), distancia)
            assert np.array_equal(nivel, tabla[ids, 0])
            assert np.array_equal(distancia, tabla[ids, 1])
    return interior


def prefijos_literales():
    """Parte de todos los X módulo 2^17, sin orientar la pareja ni usar el grafo."""
    por_signo = []
    for signo in (-1, 1):
        x = np.arange(2**17, dtype=np.int64)
        y = 9*x + signo
        diferencia = np.full(len(x), 2, dtype=np.int64)
        rayas = 0
        conteos = []
        for _ in range(17):
            px, py = x % 2, y % 2
            rayas += np.count_nonzero((diferencia == 0) & (px != py))
            diferencia += py - px
            x = np.where(px == 0, x // 2, (3*x + 1) // 2)
            y = np.where(py == 0, y // 2, (3*y + 1) // 2)
            conteos.append((np.count_nonzero((diferencia != 0) | (x != y)), rayas))
        por_signo.append(np.array(conteos))
    return por_signo[0] - por_signo[1]


def reconstruir(tabla, interior, pasos, escala):
    vivos = np.zeros(len(tabla), dtype=np.int64)
    vivos[:2] = [escala, -escala]
    saldo = np.zeros_like(vivos)
    minimo, maximo, nueva = saldo.copy(), saldo.copy(), saldo.copy()
    # Estas tres sumas se verifican directamente de nuevo al cerrar.
    totales = np.zeros(3, dtype=np.int64)
    recompensa = 0

    def reservar(ids, valores):
        # Los ids de cada llamada son distintos.
        if len(ids) == 0:
            return
        actual = saldo[ids] + valores
        baja, alta = minimo[ids], maximo[ids]
        baja_nueva, alta_nueva = np.minimum(baja, actual), np.maximum(alta, actual)
        totales[:] += [valores.sum(), (baja_nueva - baja).sum(), (alta_nueva - alta).sum()]
        saldo[ids], minimo[ids], maximo[ids] = actual, baja_nueva, alta_nueva

    filas = []
    for t in range(1, pasos + 1):
        activos = np.flatnonzero(vivos)
        valor = vivos[activos]
        mitad = np.sign(valor) * (np.abs(valor) // 2)
        resto = valor - 2*mitad
        hay_resto = resto != 0
        reservar(activos[hay_resto], resto[hay_resto])
        mueve = mitad != 0
        ids, mitad = activos[mueve], mitad[mueve]
        hijos = tabla[ids, 2:]
        assert np.all(hijos >= 0)
        # La recompensa se reconoce por el cambio de nivel en las ramas físicas.
        salen = (tabla[ids, 0] == 0) & (tabla[hijos[:, 0], 0] == 1)
        recompensa += int(2 * mitad[salen].sum())
        for rama in (0, 1):
            np.add.at(nueva, hijos[:, rama], mitad)
        assert int(nueva.sum()) == 2 * int(mitad.sum())
        ocupados = np.flatnonzero(nueva)
        fuera = ocupados[~interior[ocupados]]
        reservar(fuera, nueva[fuera])
        nueva[fuera] = 0
        muertos = ocupados[(tabla[ocupados, 0] == 0) & (tabla[ocupados, 1] == 0)]
        nueva[muertos] = 0
        activos_total = int(nueva.sum())
        sn, bn, an = map(int, totales)
        filas.append((t, activos_total + sn - an, activos_total + sn - bn,
                      recompensa + 32*bn, recompensa + 32*an))
        vivos[activos] = 0
        vivos, nueva = nueva, vivos
    ids = np.flatnonzero(vivos)
    reservar(ids, vivos[ids])
    assert tuple(totales) == (saldo.sum(), minimo.sum(), maximo.sum())
    neg = maximo - saldo
    niveles = tabla[:, 0]
    cierre = (int(niveles @ maximo), int(niveles @ neg + 32 * neg.sum()), int(neg.sum()),
              int(recompensa + 32 * minimo.sum()), int(recompensa + 32 * maximo.sum()))
    return filas, cierre


def cotejar(perfil, fichero_tabla, fichero_salida):
    completo = perfil == "completo"
    pasos, nivel, radio, normal, escala = (
        (300, 18, 12000000, 512, 2**34) if completo else (24, 4, 12, 8, 2**10))
    tabla = np.memmap(fichero_tabla, dtype=np.int32, mode="r").reshape(-1, 4)
    interior = comprobar_grafo(tabla, nivel, radio, normal)
    filas, cierre = reconstruir(tabla, interior, pasos, escala)
    esperado = [f"escala {escala}", *(" ".join(map(str, f)) for f in filas),
                "cierre " + " ".join(map(str, cierre))]
    assert esperado == Path(fichero_salida).read_text().splitlines()
    prefijos = prefijos_literales()
    for (t, la, ua, lm, um), (a, m) in zip(filas[:17], prefijos):
        assert la * 2**17 <= a * escala <= ua * 2**17
        assert lm * 2**17 <= m * escala <= um * 2**17
        assert (a == 0 if t <= 4 else a > 0)
        assert (m == 0 if t <= 2 else m < 0 if t <= 16 else m > 0)
    a, b, c, lm, um = cierre
    if completo:
        assert all(2000*f[1] > escala for f in filas[4:])
        assert all(f[3] > 0 for f in filas[16:]) and lm > 0
        assert 1000*a > 87*escala and 1000*b < 14*escala and 1000000*c < 301*escala
        assert 100 * comb(100, 50)**2 * 100**2 > 79**2 * 2**200
    print(perfil, "estados", len(tabla), "capas físicas cotejadas", len(filas))
    print("supervivencia mínima en 5..T", min(f[1] for f in filas[4:]), "sobre", escala)
    print("recompensa mínima en 17..T", min(f[3] for f in filas[16:]), "sobre", escala)
    print("cierre", *cierre)
    print("diferencias literales en t=16 sobre 65536:", *(prefijos[15] // 2))
    print("diferencias literales en t=17 sobre 131072:", *prefijos[16])


if __name__ == "__main__":
    analizador = argparse.ArgumentParser(description=__doc__)
    analizador.add_argument("perfil", choices=("miniatura", "completo"))
    analizador.add_argument("ejecutable", type=Path)
    opciones = analizador.parse_args()
    with TemporaryDirectory(prefix="cigarras_relojes_") as carpeta:
        tabla = Path(carpeta) / "tabla.bin"
        salida = Path(carpeta) / "capas.txt"
        with salida.open("w") as archivo:
            subprocess.run([opciones.ejecutable.resolve(), opciones.perfil, tabla],
                           check=True, stdout=archivo)
        cotejar(opciones.perfil, tabla, salida)
