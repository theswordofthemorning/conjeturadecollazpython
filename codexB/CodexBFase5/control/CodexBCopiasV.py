"""Codex B · Dos V consecutivas, con fecha y peso elegidos de antemano.

Por defecto compara las tablas, sin escribir en el repositorio. Para imprimir
el módulo Lean candidato se usa --lean. Python estándar, sólo enteros.
"""

import argparse
from itertools import combinations
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
POSITIVOS = ((23, 5), (24, 5), (27, 4), (32, 4), (44, 3), (49, 3))
NEGATIVOS = ((25, 4, 11), (30, 4, 17), (42, 3, 24), (47, 3, 26))


def trazo(d, x):
    peso = 0
    for _ in range(d):
        if x % 2:
            peso += 1
            x = (3*x+1)//2
        else:
            x //= 2
    return x, peso


def inversa(d, w, y):
    """Todos los orígenes, aun sin restringir a V."""
    if w == 0:
        yield 2**d * y
    elif w <= d and y % 3:
        yield from inversa(d-1, w, 2*y)
        if y % 3 == 2:
            yield from inversa(d-1, w-1, (2*y-1)//3)


def parejas(d, w, n):
    t = set(inversa(d, w, 6*n+4))
    return {(x-4)//6 for x in t if x % 6 == 4 and x+6 in t}


def posiciones(d, w):
    """Segunda construcción, a partir de las posiciones de los impares.

    El primer paso de una V es par. El último que conduce a otra V
    también lo es, pues la salida impar de T vale 2 módulo 3.
    """
    p, z = 3**w, 2**d
    datos = [set() for _ in range(p)]
    constantes = set()
    for palabra in combinations(range(1, d-1), w):
        b = 0
        for i in palabra:
            b = 3*b+2**i
        constantes.add(b)
    for b in constantes:
        if b-6*p not in constantes:
            continue
        c, r = divmod(4*p+b-4*z, 6)
        if r:
            continue
        n = (c*pow(z, -1, p)) % p
        i, r = divmod(n*z-c, p)
        if r:
            raise ValueError("Inconsistencia en la ecuación afín")
        if i >= 0:
            datos[n].add(i)
    return datos


def tabla(d, w):
    fila = []
    for n, s in enumerate(posiciones(d, w)):
        if not s or s != parejas(d, w, n):
            raise ValueError((d, w, n, "discrepancia de las dos inversiones"))
        i = max(s)
        y = 6*n+4
        if i <= n or (fila and i <= fila[-1]+1):
            raise ValueError("Orden de los bloques")
        for k in [0, 1, 2]:
            for j in [0, 1]:
                x, v = 6*(i+j+2**d*k)+4, y+6*3**w*k
                if trazo(d, x) != (v, w):
                    raise ValueError((n, k, j, "trazo"))
                if not (2*v < x and 0 <= 2**d*v-3**w*x < 2**(d-1)):
                    raise ValueError((n, k, j, "posición"))
        fila.append(i)
    if fila[-1]+1 >= fila[0]+2**d:
        raise ValueError("Orden al cambiar de período")
    return fila


def obstaculos(d):
    a = []
    for w in range(d+1):
        if d == 23 and w == 5:
            continue
        for n in range(600):
            if not parejas(d, w, n):
                a.append((w, n))
                break
        else:
            raise ValueError((d, w, "falta una obstrucción"))
    return a


def lista(fila):
    return ",\n  ".join(", ".join(map(str, fila[i:i+7])) for i in range(0, len(fila), 7))


def genera():
    lineas = [
        "import CodexBExcluyeCopias", "",
        "/- Codex B · Certificados obtenidos por CodexBCopiasV.py.",
        "   El núcleo comprueba las trayectorias y todas las exclusiones. -/",
        "namespace CodexBTablasV",
        "open CodexBDosCopias CodexBExcluyeCopias CodexBVRepetidas",
        "set_option maxHeartbeats 0", "variable {w : ℕ}", ""
    ]
    nombres = []
    resumen = []
    for d, w in POSITIVOS:
        indices = tabla(d, w)
        nombre = "copia" + str(d)
        nombres.append(nombre)
        lineas.extend([
            f"def lista{d} : List ℕ := [", "  " + lista(indices) + "]",
            f"theorem {nombre} : Copia 2 0 {d} {w} 1 (aplica {d} {w} lista{d}) := by",
            f"  apply CodexBDosCopias.tabla (by decide) (by decide +kernel)",
            "  decide +kernel", ""
        ])
        resumen.append(f"D={d} w={w} período {len(indices)} · primeras {indices[:3]}")
    for d in [21, 22, 23]:
        obs = obstaculos(d)
        nombre = "excluye" + str(d)
        nombres.append(nombre)
        excepcion = " (l : w≠5)" if d == 23 else ""
        lineas.extend([
            f"theorem {nombre}{excepcion} : ¬Dos {d} w := by",
            "  intro g", "  have u := tope g",
            "  rcases (show " + " ∨ ".join(f"w={i}" for i, _ in obs) + " by omega) with",
            "    " + "|".join("rfl" for _ in obs)
        ])
        for _, n in obs:
            lineas.append(f"  · exact excluye (n:={n}) (by decide +kernel) g")
        lineas.append("")
        resumen.append(f"D={d} · destino V_n que falta por peso " + str(dict(obs)))
    for d, w, n in NEGATIVOS:
        if parejas(d, w, n):
            raise ValueError((d, w, n))
        nombre = "excluye" + str(d)
        nombres.append(nombre)
        lineas.extend([
            f"theorem {nombre} : ¬Dos {d} {w} := excluye (n:={n}) (by decide +kernel)"
        ])
        resumen.append(f"D={d} w={w} · sin pareja para V_{n}")
    lineas.extend(["", "end CodexBTablasV"])
    lineas.extend("#print axioms CodexBTablasV." + nombre for nombre in nombres)
    return "\n".join(lineas) + "\n", "\n".join(resumen)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--lean", action="store_true", help="Imprime el certificado propuesto")
    a = p.parse_args()
    lean, resumen = genera()
    if a.lean:
        sys.stdout.write(lean)
    else:
        if lean != (BASE / "cruces/CodexBTablasV.lean").read_text(encoding="utf8"):
            raise ValueError("El módulo de certificados difiere de la reconstrucción")
        print(resumen)
        print("Doble inversión conforme en los seis certificados positivos")
