"""Certificado de siete impares entre enteros de resto dos módulo tres.

Obtiene recorridos por inversión exacta. Los contrasta caminando hacia
delante y coteja dos levantamientos de cada trayecto. --lean imprime
el archivo candidato. No se usa la optimalidad de las duraciones.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys

GRUPO = 7
RADIO = 3 ** GRUPO
ARCHIVO = Path(__file__).resolve().parents[1] / "cruces/CodexBTablaSiete.lean"


def exige(valor, mensaje):
    if not valor:
        raise ArithmeticError(mensaje)


@lru_cache(maxsize=None)
def elige(k, y):
    if k == 0:
        return int(y % 3 == 1), ()
    # Basta una ruta. En cada paso hay una opción de una a cuatro
    # divisiones inversas sin entrar en un múltiplo de tres.
    mejor = None
    for d in range(1, 4*k+2):
        if mejor is not None and d >= mejor[0]:
            break
        x, r = divmod((y << d)-1, 3)
        if r or x % 3 == 0:
            continue
        l, resto = elige(k-1, x % 3**k)
        opcion = (d+l, (d,)+resto)
        if mejor is None or opcion < mejor:
            mejor = opcion
    exige(mejor is not None, (k, y))
    return mejor


def adelante(d, x):
    w = 0
    for _ in range(d):
        if x % 2:
            x = 3*x+1
            w += 1
        x //= 2
    return x, w


def celda(i):
    y = 3*i+2
    d, saltos = elige(GRUPO, y)
    x = y
    for s in saltos:
        x, r = divmod((x << s)-1, 3)
        exige(r == 0 and x > 0 and x % 3 != 0, (i, s, x))
    if x % 3 == 1:
        x *= 2
    exige(x % 3 == 2 and d <= 18 and adelante(d, x) == (y, GRUPO), (i, x, d))
    b = (x-2)//3
    for t in (1, 589824):
        exige(adelante(d, 2+3*(b+2**d*t)) == (2+3*(i+RADIO*t), GRUPO), (i, t))
    return d, b


def imprime(filas):
    datos = ",\n  ".join(", ".join(f"({d},{b})" for d, b in filas[i:i+7])
                             for i in range(0, RADIO, 7))
    return """import CodexBCertificaSiete

/- Codex B · Producido por control/CodexBInversasSiete.py.
   Cada celda (d,b) envía 3b+2 al destino 3i+2 en d pasos de T
   con exactamente siete entradas impares. -/
namespace CodexBTablaSiete
open CodexBCertificaSiete
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def datos : List (ℕ × ℕ) := [
  """ + datos + """]

theorem tabla : Certificado datos := by
  decide +kernel

end CodexBTablaSiete
#print axioms CodexBTablaSiete.tabla
"""


def main():
    filas = [celda(i) for i in range(RADIO)]
    c = Counter(d for d, _ in filas)
    s = sum(d*n for d, n in c.items())
    m = sum(n*Fraction(33, 32)**d for d, n in c.items())/RADIO
    exige(s < 14*RADIO and m <= Fraction(23, 15), (s, m))
    exige(4*Fraction(23, 15)**1597 < Fraction(33, 32)**22244, "cola inversa")
    exige((Fraction(701, 700)**22400)*(Fraction(350, 351)**11216)
          < Fraction(63, 64), "cola del peso")
    candidato = imprime(filas)
    if sys.argv[1:] == ["--lean"]:
        sys.stdout.write(candidato)
        return
    if sys.argv[1:]:
        raise SystemExit("Uso: CodexBInversasSiete.py [--lean]")
    exige(candidato == ARCHIVO.read_text(), "La tabla Lean no coincide")
    print("Pesos", GRUPO, "casos", RADIO, "duraciones", sorted(c.items()))
    print("Media", Fraction(s, RADIO), "momento en 33/32", m)


if __name__ == "__main__":
    main()
