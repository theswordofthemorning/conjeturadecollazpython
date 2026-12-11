"""Comprueba la separación de 399 piezas de carga +32 directamente desde el CSV."""

from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def carga_primera_llegada(n, e, o):
    if n <= 0 or e < 0 or e > 10000 or not 0 <= o <= e:
        raise ValueError("Semilla o contadores fuera de los límites del certificado")
    x, impares = n, 0
    for _ in range(e):
        if x == 1:
            raise ValueError(f"{n} alcanzó 1 antes del tiempo declarado")
        if x % 2:
            impares += 1
            x = 3*x+1
        x //= 2
    if (x, impares) != (1, o):
        raise ValueError(f"Primera llegada incorrecta para {n}")
    return e-2*o


def verificar(ruta):
    inferior = 10931459492128402088
    superior = 11641944023162038952
    anterior = None
    with ruta.open(newline="", encoding="utf-8") as archivo:
        filas = list(DictReader(archivo))
    if len(filas) != 399 or 1000*superior >= 1065*inferior:
        raise ValueError("Número de testigos o ancho incorrecto")
    for fila in filas:
        n = int(fila["testigo"])
        if not inferior <= n <= superior or carga_primera_llegada(n, int(fila["E"]), int(fila["O"])) != 32:
            raise ValueError(f"Testigo inválido: {n}")
        if anterior is None:
            if fila["separador_previo"] or fila["E_sep"] or fila["O_sep"]:
                raise ValueError("La primera fila contiene un separador inesperado")
        else:
            m = int(fila["separador_previo"])
            if not anterior < m < n or carga_primera_llegada(m, int(fila["E_sep"]), int(fila["O_sep"])) == 32:
                raise ValueError(f"Separador inválido: {m}")
        anterior = n
    print("399 primeras llegadas de carga +32 y 398 separadores intercalados verificados.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path, nargs="?",
                        default=Path(__file__).with_name("certificado_399_piezas.csv"))
    verificar(parser.parse_args().csv)
