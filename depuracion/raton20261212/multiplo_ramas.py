"""Certificados afines para H(a) sólo en múltiplos de un M impar."""

import argparse
from collections import deque
from pathlib import Path
from banda_doce import PASOS, recuperar


def buscar(m, modulo, resto, factor, nodos):
    origen = modulo, resto
    pendientes = deque([origen])
    padres = {origen: None}
    while pendientes and len(padres) < nodos:
        a, b = pendientes.popleft()
        for i, j, k in PASOS:
            d, f = divmod(a*i, k)
            e, g = divmod(b*i+j, k)
            if f or g or e < 1 or d > modulo*factor or e > modulo*factor+1:
                continue
            if (d, e) in padres:
                continue
            if j == 0 and min(i, k) == 1:
                u, w = min((a, b), (d, e))
                if u % m or w % m:
                    continue
            padres[d, e] = a, b
            if d <= modulo and (e < resto or e == resto == 1 and d < modulo):
                return recuperar(padres, (d, e))[::-1]
            pendientes.append((d, e))
    return None


def cubrir(m, inicio, factor, nodos, niveles):
    pendientes = list(range(1, inicio+1))
    tabla = {}
    for nivel in range(niveles):
        modulo = inicio << nivel
        nuevos = []
        for resto in pendientes:
            camino = buscar(m, modulo, resto, factor, nodos)
            if camino:
                tabla[modulo, resto] = camino
            else:
                nuevos.extend((resto, modulo+resto))
        print("módulo", modulo, "revisadas", len(pendientes), "abiertas", len(nuevos)//2)
        if not nuevos:
            return tabla
        pendientes = nuevos
    raise ValueError(f"Quedan {len(pendientes)} clases por estudiar en el nivel siguiente")


def paso(n):
    return n//2 if n % 2 == 0 else (3*n+1)//2


def tipo(a, b, m):
    # Contraste directo en las dos órbitas. Los caminos siempre usan índices positivos.
    menor, mayor = sorted((a, b))
    x, y = 2*menor-1, 2*mayor-1
    if paso(x) == y or paso(paso(y)) == x or paso(paso(paso(y))) == paso(x):
        return 0
    assert menor % m == 0 and mayor in (2*menor, 3*menor), (menor, mayor)
    return 1


def verificar(m, tabla):
    periodo = max(a for a, _ in tabla)
    cubiertos = bytearray(periodo)
    usos = 0
    aristas = 0
    for (a, b), camino in tabla.items():
        assert camino[0] == (a, b) and 1 <= b <= a and periodo % a == 0
        for n in range(b-1, periodo, a):
            assert cubiertos[n] == 0
            cubiertos[n] = 1
        d, e = camino[-1]
        assert d <= a and 0 < e and (e < b or e == b == 1 and d < a)
        aristas += len(camino)-1
        for v in (0, 1, 2, 3, 4, 5, 79, 2**80):
            valores = [u*v+w for u, w in camino]
            assert min(valores) >= 1
            assert valores[-1] < valores[0] or valores[-1] == valores[0] == 1
            cuenta = sum(tipo(p, q, m) for p, q in zip(valores, valores[1:]))
            if v == 1:
                usos += cuenta
        print(" ".join(f"{u}v+{w}" for u, w in camino))
    assert all(cubiertos)
    print("M", m, "clases", len(tabla), "periodo", periodo, "aristas", aristas,
          "máximo", max(len(p)-1 for p in tabla.values()), "usos directos de H en v=1", usos)


def arbol(tabla, a, b):
    if (a, b) in tabla:
        return f"via_{a}_{b}"
    izq = arbol(tabla, 2*a, b)
    der = arbol(tabla, 2*a, b+a)
    return f"(dos (a:={a}) (b:={b}) {izq} {der})"


def generar(tabla, m, inicio):
    lineas = ["import MultiploRamas", "", f"namespace Multiplo.Tabla{m}",
              "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000", ""]
    for (a, b), p in tabla.items():
        lineas.extend([f"theorem via_{a}_{b} : Familia {m} {a} {b} :=",
                       f"  cert {p[-1]} {p[1:-1]} (by decide +kernel) (by decide)", ""])
    lineas.extend([f"theorem descenso : Desciende {m} := by",
                   f"  apply cubrir (D:={inicio}) (by decide)", "  intro b hb hu"])
    for b in range(1, inicio+1):
        lineas.extend([f"  by_cases h{b} : b={b}", f"  · rw [h{b}]",
                       "    exact "+arbol(tabla, inicio, b)])
    lineas.extend(["  omega", "", "#print axioms descenso", f"end Multiplo.Tabla{m}", ""])
    return "\n".join(lineas)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    for clave in ("multiplo", "inicio", "factor", "nodos", "niveles"):
        lector.add_argument("--"+clave, type=int, required=True)
    lector.add_argument("--lean", type=Path, required=True)
    p = lector.parse_args()
    if p.multiplo % 2 != 1 or min(p.multiplo, p.inicio, p.factor, p.nodos, p.niveles) < 1:
        lector.error("Se requiere un múltiplo impar y parámetros positivos")
    tabla = cubrir(p.multiplo, p.inicio, p.factor, p.nodos, p.niveles)
    verificar(p.multiplo, tabla)
    p.lean.write_text(generar(tabla, p.multiplo, p.inicio), encoding="utf-8")


if __name__ == "__main__":
    main()
