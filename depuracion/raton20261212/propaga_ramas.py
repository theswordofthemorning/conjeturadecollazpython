"""Propagar un fallo en H hasta un impar mayor de la misma parte módulo cinco."""

import argparse
from pathlib import Path

from banda_doce import explorar
from descenso_ramas import arbol


def admite(c, modulo, resto, a, b):
    if a % 5 or b % 5 not in (c, (-c) % 5):
        return False
    while a % 2 == 0 and b % 2 == 0:
        a, b = 3*a//2, 3*b//2
    return a % 2 == 0 and a >= modulo and b > resto


def cobertura(c, factor, niveles):
    pendientes = [r for r in range(3, 60, 4) if r % 5 in (c, (-c) % 5)]
    caminos = {}
    for nivel in range(niveles):
        modulo = 60*2**nivel
        nuevos = []
        for r in pendientes:
            camino = explorar((modulo, r), (2*modulo, 2*r), factor*modulo,
                              lambda a, b: admite(c, modulo, r, a, b))
            if camino:
                caminos[modulo, r] = camino
            else:
                nuevos.extend((r, r+modulo))
        pendientes = nuevos
        if not pendientes:
            break
    if pendientes:
        raise ValueError(f"Faltan caminos para c={c} en {pendientes}")
    return caminos


def verificar(c, camino):
    def T(n):
        return n//2 if n % 2 == 0 else (3*n+1)//2

    for v in [0, 1, 2, 3, 4, 5, 79, 2**80]:
        valores = [a*v+b for a, b in camino]
        m = valores[0]
        assert valores[-1] == 2*m and m % 4 == 3 and m*m % 5 == c*c % 5
        for p, q in zip(valores, valores[1:]):
            a, b = sorted((p, q))
            x, y = 2*a-1, 2*b-1
            if T(x) == y or T(T(y)) == x or T(T(T(y))) == T(x):
                continue
            assert b in (2*a, 3*a)
            while a % 2 == 0:
                a = 3*(a//2)
            assert m < a <= 576*m and a*a % 5 == c*c % 5


def generar(c, caminos):
    periodo = max(a for a, b in caminos)
    for n in range(1, periodo+1):
        cantidad = sum((n-b) % a == 0 for a, b in caminos)
        assert cantidad == int(n % 4 == 3 and n*n % 5 == c*c % 5)
    lineas = []
    for (a, b), camino in caminos.items():
        assert (a, b) == camino[0]
        verificar(c, camino)
        print(c, " ".join(f"{u}v+{w}" for u, w in camino))
        lineas.extend([f"theorem sube_{c}_{a}_{b} : Impulso {c} {a} {b} :=",
                       f"  empuje {camino[1:-1]} (by decide +kernel)", ""])
    pasos = [len(camino)-1 for camino in caminos.values()]
    print(f"c={c}, {len(caminos)} clases, {sum(pasos)} pasos, máximo {max(pasos)}.")
    lineas.extend([f"theorem avance_{c} (m : Nat) (hm : m%4=3) (hp : Parte {c} m)",
                   f"    (h : Entre {c} m) : Banda.Une m (2*m) := by", "  unfold Parte at hp"])
    for r in range(3, 60, 4):
        if r % 5 not in (c, (-c) % 5):
            continue
        arbol_r = arbol(c, 60, r, caminos, "partir_empuje", "sube")
        lineas.extend([f"  by_cases h{r} : m%60={r}",
                       f"  · have he : 60*(m/60)+{r}=m := by omega",
                       f"    have ht : Impulso {c} 60 {r} := {arbol_r}",
                       f"    have hu := ht (m/60)", "    rw [he] at hu", "    exact hu h"])
    lineas.extend(["  omega", "", f"#print axioms avance_{c}", ""])
    return lineas


def certificar(tablas, destino):
    lineas = ["import PropagaRamas", "", "namespace Ramas", "",
              "set_option maxRecDepth 4096", "set_option maxHeartbeats 4000000", ""]
    for c, caminos in enumerate(tablas):
        lineas.extend(generar(c, caminos))
    lineas.append("end Ramas")
    destino.write_text("\n".join(lineas)+"\n", encoding="utf-8")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("factor", type=int)
    opciones.add_argument("niveles", type=int)
    opciones.add_argument("--lean", required=True, type=Path)
    args = opciones.parse_args()
    certificar((cobertura(c, args.factor, args.niveles) for c in range(3)), args.lean)
