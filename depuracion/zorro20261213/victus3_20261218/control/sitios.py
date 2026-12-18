"""Segunda construcción de G_L. Cada sitio agrupa las listas que lo visitan."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess


def p(t):
    return 212383 + 589824*t


def x(t):
    return 574085 + 1594323*t


def paso(y):
    return (3*y+1)//2 if y % 2 else y//2


def trayectoria(y, plazo):
    for _ in range(plazo+1):
        yield y
        y = paso(y)


def preimagen(y):
    return (2*y-1)//3 if y % 3 == 2 else y


def componentes(n, plazo):
    sitios = {}
    vecinos = [[] for _ in range(n)]
    pisos = []
    inversas = []
    for t in range(n):
        lista = list(trayectoria(x(t), plazo))
        pisos.append(min(lista))
        inversas.append(min(map(preimagen, lista)))
        for y in lista:
            j = sitios.setdefault(y, t)
            if j != t:
                vecinos[j].append(t)
                vecinos[t].append(j)
    raices = [None]*n
    for t in range(n):
        if raices[t] is not None:
            continue
        cola = [t]
        raices[t] = t
        for j in cola:
            for i in vecinos[j]:
                if raices[i] is None:
                    raices[i] = t
                    cola.append(i)
        assert t == min(cola)
        pisos[t] = min(pisos[i] for i in cola)
        inversas[t] = min(inversas[i] for i in cola)
    return [(i, a, pisos[a], inversas[a]) for i, a in enumerate(raices)]


def cotejar(programa, n, plazo):
    proceso = subprocess.run([str(programa.resolve()), "g", str(plazo), str(n)],
                             check=True, capture_output=True, text=True)
    original = [tuple(map(int, l.split(",")[1:])) for l in proceso.stdout.splitlines()
                if l.startswith("id,")]
    nuevas = componentes(n, plazo)
    assert len(original) == n and nuevas == original
    print("N", n, "L", plazo, "raíces", sum(i == a for i, a, _, _ in nuevas),
          "votos pendientes", sum(m >= p(a) for i, a, y, m in nuevas))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesitan los controles assert de Python")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--redes", type=Path, required=True)
    parser.add_argument("--potencia", type=int, required=True)
    opciones = parser.parse_args()
    for n in (1, 2, 3, 17, 59, 79, 1111):
        for plazo in (0, 1, 7, 58, 59, 60):
            cotejar(opciones.redes, n, plazo)
    for h in range(7, opciones.potencia+1):
        cotejar(opciones.redes, 1 << h, 59)
