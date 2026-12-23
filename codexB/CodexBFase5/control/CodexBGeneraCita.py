"""R63. Genera el lector de tritos usado en la prueba de los encuentros a 16.
Sin opciones comprueba que el módulo Lean entregado coincide. Con --lean
envía el módulo por la salida estándar. Los dos certificados de corrección
se verifican en Lean sobre los padres de QuinceMenos.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys

B = Path(__file__).resolve().parents[1]
RUTA = B.parents[1]/"depuracion/zorro20261213/padres_tres_20261215.txt"
PADRES = tuple(int(f.split()[0]) for f in RUTA.read_text().splitlines())
DESTINO = B/"cruces/CodexBArbolesDeCita.lean"


def traza(x, j):
    w = 0
    for _ in range(j):
        if x % 2:
            x = 3*x+1
            w += 1
        x //= 2
    return x, w


def arbol(j):
    d = {}
    for r in sorted({t % (9 << j) for t in PADRES}):
        g, w = traza(r, j)
        assert g < 3**(2+w)
        a = d
        for _ in range(2+w):
            assert isinstance(a, dict)
            a = a.setdefault(g % 3, {})
            g //= 3
        assert not a
        a["fin"] = r, w
    return d


def hojas(d, g):
    while d and "fin" not in d:
        d = d.get(g % 3)
        g //= 3
    return d["fin"] if d else None


def serial(d, nivel=0):
    if not d:
        return "vacio"
    if "fin" in d:
        r, w = d["fin"]
        return f"(fin {r} {w})"
    medio = [serial(d.get(i), nivel+1) for i in range(3)]
    ancho = sum(map(len, medio))
    sep = " " if ancho < 78 else "\n" + " "*(4+2*nivel)
    return "(nodo" + sep + sep.join(medio) + ")"


def mascara(s):
    return sum(1 << i for i in set(s))


def prepara():
    arboles = [arbol(j) for j in range(11)]
    grupos = defaultdict(set)
    cuenta = Counter()
    for s in PADRES:
        g, p = traza(s, 16)
        for j, d in enumerate(arboles):
            q = hojas(d, g)
            if q is None:
                continue
            r, w = q
            assert w+4 <= p
            x = r + (9 << j)*(g//3**(2+w))
            assert x > s and traza(x, j)[0] == g
            k = next(i for i in range(j+1) if traza(x, i)[0] == traza(s, 16-j+i)[0])
            if k > 1:
                assert k >= 4 and (x+1) % 2**(k-1) == 2**(k-2)
            grupos[min(k, 2)].add(x % 729)
            cuenta[j, k] += 1
    assert all(not grupos[i] & grupos[m] for i in range(3) for m in range(i))
    return arboles, grupos, cuenta


def fuente(arboles, grupos):
    cabecera = """import CodexBLecturaDeCita

/- Codex B · Reproducible con control/CodexBGeneraCita.py.
   Cada hoja declara un resto y su peso. Otra tabla propone la
   fecha de entrada al comparar dos trayectos alineados. -/
namespace CodexBArbolesDeCita
open CodexBLecturaDeCita Arbol

"""
    t = ""
    for j, d in enumerate(arboles):
        t += f"def lector{j} : Arbol :=\n  {serial(d)}\n\n"
    t += "def lector : ℕ → Arbol\n"
    for j in range(11):
        t += f"  | {j} => lector{j}\n"
    t += "  | _ => vacio\n\n"
    t += f"def prefijos : ℕ := {mascara(r%1024 for r in PADRES)}\n"
    t += f"def inicio : ℕ := {mascara(grupos[0])}\n"
    t += f"def pasoUno : ℕ := {mascara(grupos[1])}\n"
    return cabecera+t+"\nend CodexBArbolesDeCita\n#print axioms CodexBArbolesDeCita.lector\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true")
    a = p.parse_args()
    if not __debug__:
        p.error("Se requieren las comprobaciones de Python")
    arboles, grupos, cuenta = prepara()
    codigo = fuente(arboles, grupos)
    if a.lean:
        sys.stdout.write(codigo)
        return
    assert codigo == DESTINO.read_text()
    print("Coincide el lector de tritos generado para los", len(PADRES), "padres")
    print("Resto binario a diez bits, número de elecciones", len({x % 1024 for x in PADRES}))
    print("Fecha, prefijos admisibles, coincidencias, distribución por primera cita")
    for j in range(11):
        a = {k: cuenta[j, k] for k in range(j+1) if (j, k) in cuenta}
        print(j, len({x % (9 << j) for x in PADRES}), sum(a.values()), a)
    print("Total de coincidencias, por padre de partida y fecha", sum(cuenta.values()))
    print("Restos módulo 729 distintos en inicio, primer paso y después de la racha",
          *(len(grupos[k]) for k in range(3)))


if __name__ == "__main__":
    main()
