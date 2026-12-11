"""Coteja la franja de exponentes por la órbita positiva y las magnitudes negativas."""
import argparse
from collections import defaultdict

from construir_visita_cuarto import etiqueta


def clasificar_magnitudes(t, maximo):
    grupos = defaultdict(list)
    for z in range(6, maximo + 1):
        x, pares = z, 0
        for _ in range(t):
            if x == 1:
                break
            if x % 2:
                x = (3*x - 1) // 2
            else:
                x //= 2
                pares += 1
        if x == 1:
            grupos[pares].append(z)
    return grupos


def cotejar(b, h, maximo):
    t = 3 * b
    grupos = clasificar_magnitudes(t, maximo)
    for e in range(3, t + 1):
        z = 2**e
        if z not in grupos[e]:
            grupos[e].append(z)
    # El representante elegido deja todos los orígenes positivos.
    u = 2 + maximo // 2**t
    m = 2**t * u - 5
    assert etiqueta(m, t) == (9**b * u - 5, 2*b)
    for e, grupo in grupos.items():
        for z in grupo:
            assert etiqueta(m + 5 - z, t) == (3**(t-e)*u - 1, t-e)

    modulo = 2**h
    fallo_adyacente = sum(etiqueta(n, h) != etiqueta(n+1, h) for n in range(modulo))
    aristas = 0
    for e in range(3, t):
        fallos = 0
        for u in range(1, modulo + 1):
            y = 3**(t-e-1)*u - 1
            mayor = 3**(t-e)*u - 1
            x, p = etiqueta(y, h)
            z, q = etiqueta(mayor, h)
            fallo = (x, p) != (z, q + 1)
            assert fallo == (etiqueta(2*y, h+1) != etiqueta(2*y+1, h+1))
            fallos += fallo
        esperados = sum(etiqueta(2*y, h+1) != etiqueta(2*y+1, h+1) for y in range(modulo))
        assert fallos == esperados
        aristas += 1
    k = min(b-3, 2)
    fallos_frente = 0
    for u in range(1, modulo + 1):
        candidato, peso = etiqueta(9**b*u-5,h)
        grupos_fallidos = []
        for e in range(b-k, b+k+1):
            y, q = etiqueta(3**(t-e)*u-1, h)
            grupos_fallidos.append((y, q+t-e) != (candidato, peso+2*b))
        fallos_frente += any(grupos_fallidos)
    fallo_hijo = sum(etiqueta(y, h+1) != etiqueta(y+1, h+1) for y in range(2*modulo))
    assert fallos_frente <= 4*fallo_adyacente + 2*k*fallo_hijo
    print(f"b={b}, h={h}: {sum(map(len, grupos.values()))} magnitudes, {aristas} pares de grupos. "
          f"Para K={k}, fallan {fallos_frente} de {modulo} clases al final del horizonte.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--horizonte", type=int, required=True)
    p.add_argument("--magnitud", type=int, required=True)
    args = p.parse_args()
    if min(args.bloques) < 3 or args.horizonte < 1 or args.magnitud < 6:
        p.error("Se requieren b≥3, h≥1 y magnitud≥6.")
    for b in args.bloques:
        cotejar(b, args.horizonte, args.magnitud)
