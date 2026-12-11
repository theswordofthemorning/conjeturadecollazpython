"""Determina los grupos equilibrados antes del primer cruce y comprueba cuándo se igualan sus pesos."""
import argparse
from collections import Counter

from construir_visita_cuarto import etiqueta, paso


def descenso(b, u, plazo):
    x = 9**b*u-5
    potencia, divisor = 9**b, 8**b
    for j in range(1, plazo+1):
        if x % 2:
            potencia *= 3
        x = paso(x)
        divisor *= 2
        if potencia < divisor:
            return j
    return None


def historial(b, u, h):
    iniciales = [(9**b*u-5, 2*b)] + [(3**(3*b-e)*u-1, 3*b-e) for e in range(3, 3*b+1)]
    capas = [iniciales]
    for _ in range(h):
        capas.append([(paso(x), p+x%2) for x, p in capas[-1]])
    return capas


def censar(b, muestras, plazo):
    tamanos = Counter()
    ejemplo = None
    cruces = familias = 0
    for u in range(2, 2+muestras):
        j = descenso(b, u, plazo)
        if j is None:
            continue
        familias += 1
        capas = historial(b, u, j-1)
        fin = capas[-1]
        indices = [i for i in range(1, len(fin)) if fin[i] == fin[0]]
        exponentes = [i+2 for i in indices]
        if not indices:
            tamanos[0] += 1
            continue
        izq, der = indices[0], indices[-1]
        huecos = der-izq+1-len(indices)
        tamanos[huecos] += 1
        # Contraste físico desde las semillas, antes del corte de los 3b pasos.
        m = 8**b*u-5
        candidato = etiqueta(m, 3*b+j-1)
        directos = [e for e in range(3, 3*b+1)
                    if etiqueta(m+5-2**e, 3*b+j-1) == candidato]
        assert directos == exponentes
        for i in range(izq+1, der):
            assert capas[0][izq][1] > capas[0][i][1] > capas[0][der][1]
            assert any(capa[i][1] in (capa[izq][1], capa[der][1]) for capa in capas)
            cruces += 1
        if huecos and ejemplo is None:
            ejemplo = (u, j, exponentes)
    print(f"b={b}, {familias}/{muestras} referencias con cruce hasta {plazo}; "
          f"espectro de huecos={dict(sorted(tamanos.items()))}, intermediarios cotejados={cruces}.")
    if ejemplo:
        u, j, exponentes = ejemplo
        print(f"  u={u} módulo 2^{j}, D por pendiente en 3b+{j}, exponentes visitantes={exponentes}.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--muestras", type=int, required=True)
    p.add_argument("--plazo", type=int, required=True)
    args = p.parse_args()
    if min(args.bloques) < 3 or min(args.plazo, args.muestras) < 1:
        p.error("Se requieren b≥3, plazo y muestras positivos.")
    for b in args.bloques:
        censar(b, args.muestras, args.plazo)
