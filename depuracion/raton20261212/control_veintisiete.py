"""Decodifica los caminos de H en múltiplos de 27 y genera la prueba de Lean."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from banda_doce import PASOS
from multiplo_ramas import generar, verificar


def leer(archivo):
    tabla = {}
    for fila in archivo.read_text(encoding="utf-8").splitlines():
        origen, resto, pasos = fila.split()
        a, b = int(origen), int(resto)
        nivel, residuo = divmod(a, 12)
        assert not residuo and nivel > 0 and nivel & (nivel-1) == 0
        assert (a, b) not in tabla and 1 <= b <= a
        camino = [(a, b)]
        tabla[a, b] = camino
        for cifra in pasos:
            i, j, k = PASOS[int(cifra)]
            d, r = divmod(i*a, k)
            e, s = divmod(i*b+j, k)
            assert r == s == 0 and d > 0 and e > 0
            if int(cifra) >= 6:
                assert min(a, d) % 27 == min(b, e) % 27 == 0
            camino.append((d, e))
            a, b = d, e
    return tabla


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("archivo", type=Path)
    lector.add_argument("--lean", type=Path, required=True)
    lector.add_argument("--listar", action="store_true")
    opciones = lector.parse_args()
    tabla = leer(opciones.archivo)
    registro = StringIO()
    with redirect_stdout(registro):
        verificar(27, tabla)
    texto = registro.getvalue()
    print(texto if opciones.listar else texto.splitlines()[-1])
    opciones.lean.write_text(generar(tabla, 27, 12), encoding="utf-8")


if __name__ == "__main__":
    main()
