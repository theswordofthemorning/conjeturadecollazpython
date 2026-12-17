"""Control del reloj de discordancias bajo el sesgo de la primera trayectoria."""

import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


RUTA = Path(__file__).resolve().parent
ESCALA = 10 ** 7
PESO = 31239
TOTAL = 50000


def referencia(bits, pasos):
    """Sin antiperiodicidad. Recorre los dos valores de la cifra que falta."""
    def nivel(n):
        return 1 if n == 1 else max(2, 2 ** (n - 2))

    tabla = [[-ESCALA, ESCALA]]
    for n in range(2, bits + pasos + 1):
        m = min(n, bits)
        modulo = 2 ** m
        nueva = []
        for j in range(nivel(m)):
            a = pow(3, j, modulo)
            fila = []
            for d in range(modulo):
                suma = 0
                for u, prob in ((0, TOTAL - PESO), (1, PESO)):
                    v = (u - d) % 2
                    # Calcular con una pareja física, admitiendo enteros con signo.
                    y = v
                    x = a * y + d
                    x = (3 * x + 1) // 2 if x % 2 else x // 2
                    y = (3 * y + 1) // 2 if y % 2 else y // 2
                    i = (j + u - v) % nivel(m)
                    c = (x - pow(3, i, modulo) * y) % (modulo // 2)
                    suma += prob * tabla[i % len(tabla)][c]
                if n <= bits:
                    fila.append((1 if suma >= 0 else -1) * (abs(suma) // TOTAL))
                else:
                    fila.append(-(-suma // TOTAL))
            if n == bits:
                fila = [abs(x) + bits - 1 for x in fila]
            if n >= bits:
                fila = list(map(max, fila[:modulo // 2], fila[modulo // 2:]))
            nueva.append(fila)
        tabla = nueva
    return [max(fila) for fila in tabla]


def cotejar(bits, extras, completa):
    with TemporaryDirectory() as destino:
        for fuente in ("reloj_sesgado", "contraste_reloj_sesgado"):
            programa = Path(destino) / fuente
            subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-fopenmp",
                            RUTA / (fuente + ".cpp"), "-o", programa], check=True)
            for n in bits:
                for k in extras:
                    salida = subprocess.check_output([programa, str(n), str(k)])
                    assert list(map(int, salida.split())) == referencia(n, k)
            if completa:
                salida = subprocess.check_output([programa, "15", "13"])
                assert salida == (RUTA / "cotas_reloj_sesgado.txt").read_bytes()
            print(f"{fuente}, bits={bits}, pasos={extras}, completa={completa}")


def coste():
    fichero = RUTA / "cotas_reloj_sesgado.txt"
    cotas = list(map(int, fichero.read_text(encoding="ascii").split()))
    assert len(cotas) == 8192 and all(0 <= c <= ESCALA + 14 for c in cotas)
    print("SHA-256", sha256(fichero.read_bytes()).hexdigest())
    print("Filas, mínimo, máximo", len(cotas), min(cotas), max(cotas))
    exceso = [max(0, c - 190000) for c in cotas]
    # En la clase cero los múltiplos positivos de 8192 tienen valoración
    # media 14. Para las demás clases la valoración queda fijada.
    def coste_visita(j):
        if j == 0:
            return 19
        if j % 2:
            return 4
        return 5 + (j & -j).bit_length() - 1

    numerador = sum(coste_visita(j) * x for j, x in enumerate(exceso))
    media = Fraction(numerador, ESCALA * len(cotas))
    assert numerador == 468860077 and media < Fraction(6, 1000)
    print("Suma ponderada, denominador y media", numerador, ESCALA * len(cotas), media)
    assert 2 ** 79247 < 3 ** 50000 < 2 ** 79249
    assert (16 * 100000 + 960 * 62477) * 79249 < 976 * 100000 * 50000
    assert (16 * 100000 + 960 * 62479) * 79247 > 976 * 100000 * 50000
    c = Fraction(19, 1000) + 2 * 27 * Fraction(1, 100000)
    error = (c + Fraction(3, 1000)) / (1 - Fraction(3, 1000))
    assert error < Fraction(23, 1000)
    margen = (Fraction(4, 11) * (Fraction(2, 125) - Fraction(1, 5000))
              - Fraction(1, 4) * Fraction(23, 1000) * Fraction(120, 125)
              - Fraction(1, 5000))
    assert margen > 0
    print("Error y margen tras prolongar", error, margen)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--bits", type=int, nargs="+", required=True)
    opciones.add_argument("--extras", type=int, nargs="+", required=True)
    opciones.add_argument("--completa", action="store_true")
    arg = opciones.parse_args()
    assert all(4 <= n <= 15 for n in arg.bits) and all(0 <= k <= 50 for k in arg.extras)
    coste()
    cotejar(arg.bits, arg.extras, arg.completa)
