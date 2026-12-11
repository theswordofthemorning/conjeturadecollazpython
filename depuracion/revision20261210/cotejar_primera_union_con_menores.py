"""Fecha la primera visita de cualquier origen menor, dejando completos sus relojes."""
import argparse

from cotejar_una_progresion_suficiente import paso


def censar(limite, plazo):
    marcados = {1: (1, 0), 2: (1, 1)}
    alturas = {1: 0, 2: 1}
    primeras = {}
    for x in range(2, limite+1):
        camino = []
        y = x
        while y not in marcados:
            if len(camino) >= plazo:
                raise ValueError(f'Falta resolver el origen {x}.')
            camino.append(y)
            y = paso(y)
        primeras[x] = (len(camino), y, *marcados[y])
        for i, z in enumerate(camino):
            marcados[z] = x, i
            alturas[z] = alturas[y]+len(camino)-i

    # En el árbol detenido se propaga el menor origen de cada rama hacia el 1.
    menor = {y: y if y <= limite else limite+1 for y in alturas}
    menor[2] = 1
    for y in sorted(alturas, key=alturas.get, reverse=True):
        if y > 1:
            z = paso(y)
            assert alturas[z]+1 == alturas[y]
            menor[z] = min(menor[z], menor[y])
    grupos = [0, 0, 0]
    record = 0
    for x, (j, y, a, h) in primeras.items():
        z = x
        for _ in range(j):
            assert menor[z] == x
            z = paso(z)
        assert z == y and menor[y] == a < x
        esperado = 1 if a == 1 and y == 2 else alturas[a]-alturas[y]
        assert h == esperado
        grupos[0 if j == 0 else 1 if y >= x else 2] += 1
        if j > record:
            print(f'Récord x={x}, j={j}, encuentro={y}, menor origen={a}, h={h}.')
            record = j
    assert sum(grupos) == limite-1
    print(f'Orígenes 2..{limite}: {grupos[0]} visitados en el origen, {grupos[1]} '
          f'en un paso posterior anterior al descenso, {grupos[2]} al descender.')
    print(f'Sitios distintos: {len(alturas)}. Todos llegan al ciclo del 1.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--hasta', type=int, required=True)
    ap.add_argument('--pasos', type=int, required=True)
    args = ap.parse_args()
    if args.hasta < 2 or args.pasos < 1:
        ap.error('Se requiere un límite de al menos dos y un plazo positivo.')
    censar(args.hasta, args.pasos)
