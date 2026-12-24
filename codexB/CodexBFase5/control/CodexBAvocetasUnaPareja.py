"""Control independiente de R1158–1173. Usa listas de índices, sin mapa de bits.

Comprobar las quince máscaras desde las preimágenes. Para cada residuo del
módulo E y de la entrada x se trabaja con la coordenada entera k de x+Ek.
Todas las filas de una ronda leen únicamente los hechos anteriores.
"""

import argparse
from functools import lru_cache
from pathlib import Path
import re


FUENTE = Path(__file__).resolve().parents[1] / "cruces" / "CodexBAvocetasQuincePasosPosibles.lean"


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def atajo(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def aplica(x, pasos):
    for _ in range(pasos):
        x = atajo(x)
    return x


@lru_cache(None)
def cadena(a, t, x):
    if not a:
        return ()
    for k in range(1, min(4, 7 - t) + 1):
        y, r = divmod(2**k * x - 1, 3)
        if not r:
            resto = cadena(a - 1, t + k, y)
            if resto is not None:
                return (k,) + resto
    return None


def tablas(fuente):
    filas = re.findall(r"^  ⟨(\d+),(\d+),(\d+)⟩", fuente.read_text(encoding="utf8"), re.M)
    pasos = []
    for t, a, mascara in filas:
        t, a, mascara = int(t), int(a), int(mascara)
        m = 3**a
        permitidos = {x for x in range(m) if cadena(a, t, x) is not None}
        exige(sum(2**x for x in permitidos) == mascara, t, a, mascara)
        h = 2**t * m
        for r in sorted(permitidos):
            x = r or m
            e = 128
            salto = h * e
            cuantos = 0
            y = x
            for k in cadena(a, t, r):
                exige((2**k * y - 1) % 3 == 0 and salto % 3 == 0, t, a, r, k)
                y, salto = (2**k * y - 1) // 3, 2**k * salto // 3
                cuantos += k
            exige(0 < y < salto == 2**(t + cuantos) * e <= 128 * e, t, a, r)
            for p in range(4):
                exige(aplica(y + p * salto, cuantos) == x + p * h * e, t, a, r, p)
        pasos.append((h, m, permitidos))
    exige(len(pasos) == len({h for h, _, _ in pasos}) == 15, pasos)
    return pasos


def rondas(pasos, entrada, escala, solo_altas):
    arcos = [(k, k + h, k + 2*h, k + 3*h)
             for h, m, permitidos in pasos for k in range(h)
             if (entrada + escala * k) % m in permitidos]
    conocidos = set(range(128))
    objetivo = set(range(128, 256))
    for n in range(1, 17):
        nuevos = set()
        for a, b, c, d in arcos:
            if solo_altas or (a in conocidos and b in conocidos):
                if c in conocidos:
                    nuevos.add(d)
                if d in conocidos:
                    nuevos.add(c)
        conocidos.update(nuevos)
        if objetivo <= conocidos:
            return n
    raise ValueError((entrada, escala, objetivo - conocidos))


def comprueba(fuente):
    pasos = tablas(fuente)
    print("pasos", *(h for h, _, _ in pasos))
    print("residuos", *(len(a) for _, _, a in pasos))
    base = []
    for x in range(1, 256):
        y = x
        for n in range(82):
            if y == 1:
                base.append(n)
                break
            y = atajo(y)
    exige(len(base) == 255 and max(base) == 81, base)
    print("base 1..255, primer uno a más tardar", max(base))
    modulos = {pow(2, i, 81) for i in range(54)}
    exige(modulos == {i for i in range(81) if i % 3}, modulos)
    for solo_altas in (False, True):
        print("sólo las dos altas" if solo_altas else "dos bajas y una alta")
        maximos = [max(rondas(pasos, r, e, solo_altas) for r in range(81))
                   for e in sorted(modulos)]
        print("máximos por E en orden creciente de los restos unidad", *maximos)
        print("filas", 81 * len(maximos), "máximo", max(maximos))


def principal():
    analizador = argparse.ArgumentParser(description=__doc__)
    analizador.add_argument("--fuente", type=Path, default=FUENTE)
    comprueba(analizador.parse_args().fuente)


if __name__ == "__main__":
    principal()
