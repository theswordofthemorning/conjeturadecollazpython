"""Buscar descensos por índices, con una sola clase de H hasta signo módulo cinco."""

import argparse
from collections import deque
from pathlib import Path

from banda_doce import PASOS, recuperar


def buscar(c, modulo, resto, factor, nodos):
    origen = (modulo, resto)
    pendientes = deque([origen])
    padres = {origen: None}
    while pendientes and len(padres) < nodos:
        a, b = pendientes.popleft()
        for i, j, k in PASOS:
            d, f = divmod(a*i, k)
            e, g = divmod(b*i+j, k)
            if f or g or e < 1 or d > modulo*factor or (d, e) in padres:
                continue
            if j == 0 and min(i, k) == 1:
                u, w = min((a, b), (d, e))
                if u % 5 != 0 or w % 5 not in (c, (-c) % 5):
                    continue
            padres[d, e] = a, b
            if d <= modulo and (e < resto or (e == resto == 1 and d < modulo)):
                return recuperar(padres, (d, e))[::-1]
            pendientes.append((d, e))
    return None


def comprobar(c, camino):
    # Se evalúan enteros concretos, sin usar las fórmulas de transición de la búsqueda.
    def T(n):
        return n//2 if n % 2 == 0 else (3*n+1)//2

    usos = 0
    for v in [0, 1, 2, 3, 4, 5, 79, 2**80]:
        valores = [a*v+b for a, b in camino]
        assert min(valores) >= 1
        assert valores[-1] < valores[0] or valores[-1] == valores[0] == 1
        for a, b in zip(valores, valores[1:]):
            menor, mayor = sorted((a, b))
            x, y = 2*menor-1, 2*mayor-1
            if T(x) == y or T(T(y)) == x or T(T(T(y))) == T(x):
                continue
            assert mayor in (2*menor, 3*menor)
            assert menor**2 % 5 == c*c % 5
            while menor % 2 == 0:
                menor = 3*(menor//2)
            assert menor**2 % 5 == c*c % 5
            if menor % 4 == 3:
                z = (3*menor-1)//4
                restos = ({11}, {8, 14}, {2, 5})[c]
                assert z % 15 in restos and (9*z+2) % 15 in restos
            if v == 1:
                usos += 1
    return usos


def cubrir(c, factor, nodos, niveles):
    pendientes = list(range(1, 61))
    resultado = {}
    for nivel in range(niveles):
        modulo = 60*2**nivel
        nuevos = []
        for r in pendientes:
            camino = buscar(c, modulo, r, factor, nodos)
            if camino:
                resultado[modulo, r] = camino
            else:
                nuevos.extend((r, modulo+r))
        pendientes = nuevos
        if not pendientes:
            break
    if pendientes:
        raise ValueError(f"Cobertura incompleta para c={c}. Faltan {pendientes}")
    periodo = max(a for a, b in resultado)
    for n in range(1, periodo+1):
        assert sum((n-b) % a == 0 for a, b in resultado) == 1
    return resultado


def arbol(c, a, b, caminos, lema="partir", nombre="via"):
    if (a, b) in caminos:
        return f"{nombre}_{c}_{a}_{b}"
    izquierda = arbol(c, 2*a, b, caminos, lema, nombre)
    derecha = arbol(c, 2*a, b+a, caminos, lema, nombre)
    return f"({lema} (a:={a}) (b:={b}) {izquierda} {derecha})"


def generar(c, caminos):
    lineas = []
    pasos, usos, mayor = 0, 0, 0
    for (a, b), camino in caminos.items():
        assert (a, b) == camino[0]
        pasos += len(camino)-1
        mayor = max(mayor, len(camino)-1)
        usos += comprobar(c, camino)
        print(c, " ".join(f"{u}v+{w}" for u, w in camino))
        lineas.extend([f"theorem via_{c}_{a}_{b} : Familia {c} {a} {b} :=",
                       f"  certificado {camino[-1]} {camino[1:-1]} (by decide +kernel) (by decide)", ""])
    print(f"c={c}, {len(caminos)} clases, {pasos} pasos, máximo {mayor}, {usos} usos de H en v=1.")
    lineas.extend([f"theorem descenso_{c} : ∀ n, 1<n → Reuniones {c} → Cae n := by",
                   "  apply cubrir", "  intro b hb hu"])
    for r in range(1, 16):
        lineas.extend([f"  by_cases h{r} : b={r}",
                       f"  · rw [h{r}]", "    exact "+arbol(c, 15, r, caminos)])
    lineas.extend(["  omega", "", f"#print axioms descenso_{c}", ""])
    return lineas


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("factor", type=int)
    opciones.add_argument("nodos", type=int)
    opciones.add_argument("niveles", type=int)
    opciones.add_argument("--lean", required=True, type=Path)
    args = opciones.parse_args()
    salida = ["import DescensoRamas", "", "namespace Ramas", "",
              "set_option maxRecDepth 4096", "set_option maxHeartbeats 2000000", ""]
    for clase in range(3):
        tabla = cubrir(clase, args.factor, args.nodos, args.niveles)
        salida.extend(generar(clase, tabla))
    salida.append("end Ramas")
    args.lean.write_text("\n".join(salida)+"\n", encoding="utf-8")
