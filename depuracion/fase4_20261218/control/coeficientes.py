"""Busca otra llegada al comparar las constantes relativas a V=4a+5."""
from argparse import ArgumentParser
from collections import Counter


def derecha(a):
    q = a+1
    while q%2 == 0:
        q = 3*q//2
    return q%4 == 1


def antiguo(a):
    return derecha(a) or (a%4 == 2 and derecha(a//4)) or a%16 == 1


def ampliar(tabla, indice):
    hijos = {}
    for r, (peso, palabra) in tabla.items():
        for bit in (0, 1):
            c = r if bit == 0 else 3*r+(1 << indice)
            nuevo = peso+bit, palabra+str(bit)
            if c not in hijos or nuevo[0] > hijos[c][0]:
                hijos[c] = nuevo
    return hijos


def entradas():
    return {g: {r: par for r, par in ampliar(ampliar({-g:(0, "")}, 0), 1).items() if r%2}
            for g in (1, 5, 7, 10)}


def seguir(h):
    candidatos = entradas()
    casos = [(a, a, -5, 0, "") for a in range(1 << h) if not antiguo(a)]
    print("h", h, "orígenes", 1 << h, "muestra fuera de las reglas", len(casos))
    primeros = {}
    for j in range(1, h+1):
        pendiente = []
        faltan = Counter()
        for g, tabla in candidatos.items():
            candidatos[g] = ampliar(tabla, j+1)
        for a, x, r, w, palabra in casos:
            u = x%2
            palabra += str(u)
            if u:
                r = 3*r+(1 << (j+1))
                w += 1
            x = (x if not u else 3*x+1)//2
            assert (x << (j+2)) == 3**w*(4*a+5)+r
            for g, tabla in candidatos.items():
                if r not in tabla:
                    continue
                v, otra = tabla[r]
                e = w-v
                if -15 <= e <= (8 if g == 1 else -1):
                    faltan[g, e] += 1
                    if (g, e) not in primeros:
                        primeros[g, e] = a, j, r, palabra, otra
                    break
            else:
                pendiente.append((a, x, r, w, palabra))
        casos = pendiente
        print(j, "nuevas", sorted(faltan.items()), "pendientes", len(casos),
              "con R negativo", sum(r<0 for a, x, r, w, p in casos))
    for clave, datos in sorted(primeros.items()):
        print("g,e", *clave, "a,j,r y palabras", *datos)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    o = p.parse_args()
    if not 4 <= o.bits <= 17:
        p.error("Exploración de 4 a 17 bits")
    seguir(o.bits)
