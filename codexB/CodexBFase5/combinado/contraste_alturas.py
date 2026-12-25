"""Contrastar los candidatos de R2132 usando la corrección aditiva."""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
F = runpy.run_path(str(AQUI/"contraste_frontera.py"))
R = runpy.run_path(str(AQUI/"contraste_retrasos.py"))
exigir = F["exige"]


def verificar(esquinas, lote):
    umbral = R["borde"](721)
    cuenta = Counter()
    total = mayor = 0
    with gzip.open(esquinas, "rt") as f, gzip.open(lote, "rt") as g:
        for a, b in zip(f, g, strict=True):
            r, x, es, _, _, fr = json.loads(a)
            caso, padre, tipo, obs = json.loads(b)
            h, k, y, w, p = es[0]
            exigir(umbral < x <= 523802166856383 and h <= 688 and k <= 721, ("rango", r))
            exigir((caso, padre, tipo) == ("P"+str(r), r, "padre"), ("caso", r))
            exigir(max(16, h) == max(16, fr[0][0]), ("primera regla", r))
            exigir(obs[0][3] == dict(x=x, H=h, k=k, y=y, w=w, p=p), ("encuentro", r))
            v, pesos = F["pasos"](x, h)
            yv, ps = F["pasos"](y, k)
            exigir((v[h], pesos[h], ps[k]) == (yv[k], w, p) and 0 < y < x, ("precios", r))
            exigir(3**p*2**h >= 2**k*3**w, ("comparación", r))
            dato = obs[1][3]
            if h == 0:
                exigir(obs[1][2:] == ["inmediato", dict(plazos=[])], ("fecha cero", r))
                continue
            J, extra = h-1, 0
            exigir(min(v[:h]) == x and obs[1][2] == ("hasta16" if h <= 16 else "despues16"), ("piso", r))
            for j in range(J):
                if v[j] & 1:
                    extra = extra*3+2**j
            entradas = len(dato["plazos"])
            exigir(extra == (v[J] << J)-3**pesos[J]*x, ("fórmula", r))
            exigir(entradas == (extra+3**pesos[J]-1)//3**pesos[J], ("intervalo", r))
            exigir((dato["J"], int(dato["z"]), dato["w"]) == (J, v[J], pesos[J]), ("destino", r))
            for i, tiempo in enumerate(dato["plazos"]):
                pasos = F["pasos"](x+i, tiempo)[0]
                exigir(1 <= tiempo <= 721 and min(pasos[:-1]) >= x > pasos[-1], ("primera bajada", r, i))
                mayor = max(mayor, tiempo)
            total += entradas
            cuenta[h > 16] += entradas
    print("Total de controles", total, "máximo", mayor, "por plazo mayor de 16", cuenta)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--esquinas", type=Path, required=True)
    p.add_argument("--lote", type=Path, required=True)
    verificar(**vars(p.parse_args()))
