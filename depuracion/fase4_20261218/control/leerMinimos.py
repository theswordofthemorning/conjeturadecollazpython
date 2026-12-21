"""Testigo de cada cambio de mínimo, duración y primer descenso en el atajo."""
from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader
from pathlib import Path


def filas(ruta):
    with ruta.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            yield {k: int(v) for k, v in fila.items()}


def revisar(x, tope):
    # Primer descenso real. Se comprueba también la separación de
    # pendientes que permite conservarlo en toda la progresión.
    y = x
    historial = []
    w = 0
    for i in range(tope):
        if i >= 16:
            historial.append((i, y, w))
        if y % 2:
            y = 3*y+1
            w += 1
        y //= 2
        if y < x:
            break
    else:
        raise ValueError(f"No se halló descenso de {x} hasta {tope}")
    j = i+1
    assert j > 16 and 3**w < 2**j and 7863*w <= 4961*j
    # Lectura al revés. Un signo adverso rechaza al consumirse la
    # paridad que lo resuelve, nunca en la fecha de la petición.
    fallo, par = j, j+1
    for i, z, v in reversed(historial):
        assert z % 3 in (1, 2)
        if z % 3 == 1:
            par = j+1 if z % 2 else i+1
        if 7863*(v+z%2) <= 4961*(i+1):
            fallo = i+1
        if 7863*(v-1) <= 4961*i:
            fallo = min(fallo, par)
    return fallo, j, w, y


def main():
    p = ArgumentParser(description=__doc__)
    for nombre in ("padres", "marcas", "censo", "ultimos"):
        p.add_argument("--"+nombre, type=Path, required=True)
    p.add_argument("--fecha", type=int, required=True)
    p.add_argument("--tope", type=int, required=True)
    op = p.parse_args()
    assert op.fecha == 389 and op.tope >= op.fecha
    padres = [int(s.split()[0]) for s in op.padres.read_text(encoding="utf-8").splitlines()]
    assert len(set(padres)) == len(padres) == 6800
    tramos = defaultdict(list)
    for fila in filas(op.marcas):
        r, t = fila["padre"], fila["t"]
        x = r+589824*t
        h, j, w, y = revisar(x, op.tope)
        inicio = tramos[r][-1][2] if tramos[r] else 16
        assert inicio < h and inicio <= op.fecha
        assert min(h, op.fecha+1) == fila["rechazo_acotado"]
        assert t < 2**(inicio-16) and (not tramos[r] or tramos[r][-1][1] < t)
        tramos[r].append((inicio, t, h, j, w, y))
    assert set(tramos) == set(padres)

    # Cruce por identidad con los supervivientes de F4-70 ya registrados.
    pequenos = {}
    for f in filas(op.censo):
        if f["descarte"] > op.fecha:
            pequenos.setdefault(f["padre"], []).append(f["t"])
    datos = []
    with op.ultimos.open("w", encoding="utf-8") as f:
        print("padre,t,origen,desde,rechazo,primer_descenso,peso,menor", file=f)
        for r in sorted(padres):
            a, t, h, j, w, y = tramos[r][-1]
            assert h > op.fecha
            assert min(t, 2**21) == min(pequenos.get(r, [2**21]))
            datos.append((r, t, a, h, j))
            print(r, t, r+589824*t, a, h, j, w, y, file=f, sep=",")
    print("Padres y tramos", len(datos), sum(map(len, tramos.values())))
    print("Rangos hasta el primer superviviente incluido", sum(d[1]+1 for d in datos))
    print("Mínimos anteriores a 2^21", len(pequenos))
    print("Menor t y padre", min((t, r) for r, t, *_ in datos))
    print("Mayor t y padre", max((t, r) for r, t, *_ in datos))
    print("Último rechazo y padre", max((h, r) for r, t, a, h, j in datos))
    print("Última caída y padre", max((j, r) for r, t, a, h, j in datos))
    print("Mayor duración, padre y t", max((h-a, r, t)
          for r in padres for a, t, h, j, w, y in tramos[r]))
    print("Mayor espera entre rechazo y caída en 389, padre y t",
          max((j-h, r, t) for r, t, a, h, j in datos))
    print("Anticipo estricto del rechazo en 389", sum(h < j for r, t, a, h, j in datos))
    print("Mayor fecha de caída de cualquier mínimo registrado",
          max(j for r in padres for a, t, h, j, w, y in tramos[r]))


if __name__ == "__main__":
    main()
