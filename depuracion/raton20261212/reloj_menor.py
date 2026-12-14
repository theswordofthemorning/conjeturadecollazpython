"""Plazos exactos del visitante de cada fila. Genera certificados para RelojMenor.lean."""

import argparse
from pathlib import Path

from ventana_familias import ruta


def datos(r, maximo, tope):
    """Mejor j para cada sitio entre los visitantes ya insertados."""
    previos = {}
    testigos = []
    J = -1
    for k in range(maximo+1):
        n = r+96*k
        sitios = ruta(n, tope)
        if k:
            j, l, i = min((*previos[z], i) for z, i in sitios.items() if z in previos)
            testigos.append((l, i, j))
            if j > J:
                J, peor, t = j, k, sitios[1]
        for z, i in sitios.items():
            previos[z] = min((i, k), previos.get(z, (tope+1, k)))
        d, e = min(previos[z] for z in (1, 2, 4, 8) if z in previos)
        if d <= J:
            return J, peor, t, e, d, testigos
    raise ValueError(f"Falta aumentar --indices en la fila {r}")


def clasico(n, pasos):
    for _ in range(pasos):
        yield n
        if n & 1:
            n = 3*n+1
        n >>= 1


def contrastar(r, J, peor, t, e, d, testigos):
    """Comprobar las dos desigualdades sin el registro de mínimos."""
    assert e <= len(testigos) and d <= J
    assert list(clasico(r+96*e, d+1))[-1] in (1, 2, 4, 8)
    for k, (l, i, j) in enumerate(testigos, 1):
        assert 0 <= l < k and 0 <= j <= J
        assert list(clasico(r+96*k, i+1))[-1] == list(clasico(r+96*l, j+1))[-1]
    assert peor > 0
    tramo = list(clasico(r+96*peor, t+2))
    assert tramo[-2:] == [1, 2]
    for l in range(peor):
        assert set(tramo).isdisjoint(clasico(r+96*l, J))
    l, i, j = testigos[peor-1]
    assert j == J
    return r+96*peor, r+96*l, i, tramo[i], r+96*e, d


def emitir(archivo, r, J, peor, t, e, d, testigos):
    print(f"theorem fila{r} : Optimo {r} {J} := by", file=archivo)
    print(f"  apply exacto (k:={peor}) (t:={t}) _ (by decide) (by decide +kernel) (by decide +kernel)", file=archivo)
    print(f"  apply cota (e:={e}) (j:={d}) _ (by decide) (by decide +kernel)", file=archivo)
    for l, i, j in reversed(testigos[:e]):
        print(f"  refine ⟨⟨{l},{i},{j},by decide,by decide,by decide +kernel⟩,?_⟩", file=archivo)
    print(f"  exact True.intro\n#print axioms fila{r}", file=archivo)


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--indices", type=int, required=True)
    argumentos.add_argument("--tope", type=int, required=True)
    argumentos.add_argument("--lean", type=Path, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(opciones.indices, opciones.tope) < 1:
        raise ValueError("Se requieren límites positivos y aserciones")
    print("r J mayor_extremo menor i sitio representante_final pasos_hasta_8_4_2_1")
    plazos = []
    with opciones.lean.open("w", encoding="utf-8") as archivo:
        print("import RelojMenor\nopen RelojMenor\nset_option maxHeartbeats 6000000", file=archivo)
        for r in range(1, 97):
            valores = datos(r, opciones.indices, opciones.tope)
            print(r, valores[0], *contrastar(r, *valores))
            emitir(archivo, r, *valores)
            plazos.append(valores[0])
    print("Máximo", max(plazos), "filas", [r for r, d in enumerate(plazos, 1) if d == max(plazos)])


if __name__ == "__main__":
    ejecutar()
