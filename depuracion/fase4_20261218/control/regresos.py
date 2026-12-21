"""Presupuesto de imágenes por descenso a un bloque de tamaño menor."""
from argparse import ArgumentParser
from collections import Counter


def rebaja(h, j, base):
    return base + 2*((1+min(j, h-j)).bit_length()-1)


def quedan(h, base):
    fila = {0: 1}
    cortes = Counter()
    tres = [3**w for w in range(h+1)]
    for j in range(1, h+1):
        a = rebaja(h, j, base)
        siguientes = Counter()
        fuera = False
        for w, n in fila.items():
            for d in (w, w+1):
                if tres[d] << a <= 1 << j:
                    fuera = True
                else:
                    siguientes[d] += n
        if fuera:
            assert j >= a
            cortes[h-a] += 1
        fila = siguientes
    return sum(fila.values()), cortes


def presupuestos(H, base):
    c = [1]
    plazos = [0]
    for h in range(1, H+1):
        g, cortes = quedan(h, base)
        v = g+sum(c[p]*n for p, n in cortes.items())
        c.append(min(1 << h, v))
        plazos.append(h+plazos[max(0, h-base)])
        yield h, g, v, c[-1], plazos[-1]


def iterar(x, k):
    for _ in range(k):
        x = (3*x+1)//2 if x%2 else x//2
    return x


def directo(h, base, plazo):
    g = 0
    imagen = set()
    for x in range(1 << h):
        y, w = x, 0
        for j in range(1, h+1):
            w += y%2
            y = iterar(y, 1)
            a = rebaja(h, j, base)
            if 3**w*2**a <= 2**j:
                assert y < 2**(h-a)
                break
        else:
            g += 1
        imagen.add(iterar(y, plazo-j))
    return g, len(imagen)


def ensayo(bases, anchos, fisico):
    for base in bases:
        primero = None
        for h, g, v, c, plazo in presupuestos(max(anchos), base):
            if primero is None and c < 2**h:
                primero = h
            if h<=fisico:
                q, m = directo(h, base, plazo)
                assert q==g and m<=c
            if h in anchos:
                print("b", base, "h", h, "plazo", plazo, "buenas", g,
                      "pago", v, "techo", c, "imagen", m if h<=fisico else "-")
        print("b", base, "primer ahorro", primero, "control físico hasta", fisico)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bases", nargs="+", type=int, required=True)
    p.add_argument("--anchos", nargs="+", type=int, required=True)
    p.add_argument("--fisico", type=int, required=True)
    o = p.parse_args()
    assert min(o.bases)>0 and min(o.anchos)>0 and 0<=o.fisico<=max(o.anchos)
    ensayo(o.bases, o.anchos, o.fisico)
