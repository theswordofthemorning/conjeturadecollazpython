"""Al tocar por última vez el borde exacto, recuperar el resto y la fórmula."""
from control_cajas import E, U, D, CIERRES, DIRECTAS, camino
from control_reinicios import avanzar, padres, paso
from certificar_cajas import cerrar

BORDES = [(7, 3563, 11, 251), (7, 53207, 34, 10785205985),
          (8, 43649, 22, 56889), (9, 40445, 22, 3380927)]


def sufijo(k_max, c_max, raiz):
    nodos = set(cerrar(k_max, c_max-1, raiz))
    entradas = {a for e in nodos for a in padres(*e)
                if a[1] == c_max and (not k_max or a[0] <= k_max)}
    assert len(entradas) == 1
    e = entradas.pop()
    vistos = [e]
    while e != (raiz, 1):
        hijos = [a for a in avanzar(*e) if a in nodos]
        assert len(hijos) == 1 and hijos[0] not in vistos
        e = hijos[0]
        vistos.append(e)
    assert not set(avanzar(*e)) & nodos
    return vistos+([(1, -1), (0, 1)] if raiz == 2 else [(0, 0)])


def comprobar():
    print('k c pasos resto peso salida lado de menor peso, otra salida')
    for j, (k, c, l, r) in enumerate(BORDES):
        tramo = sufijo(0 if j in (0, 3) else k, c, 1 if j else 2)
        assert tramo[0] == (k, c) and len(tramo) == l+1 and 0 < r < 1 << l
        x, y = r, 3**k*r+c
        p, q = 0, k
        for a, b in tramo[1:]:
            assert x % 2 or y % 2
            p, q = p+x % 2, q+y % 2
            x, y = paso(x), paso(y)
            assert q-p == a and (y-3**a*x if a else abs(y-x)) == b
        assert p == q and x-y == int(j == 0)
        print(k, c, l, r, p, x, y)
        piezas = [E, U, D] if not j else [CIERRES[j-1], DIRECTAS[j-1]]
        for h, n in piezas:
            ruta = list(camino(h, n))[-l-1:]
            assert [(a, b) for _, a, b, *_ in ruta] == tramo
            _, _, _, u, v, z, w = ruta[0]
            t, resto = divmod(z if u < v else w, 1 << l)
            assert resto == r
            assert sorted(ruta[-1][-2:]) == [y+3**p*t, x+3**p*t]


if __name__ == '__main__':
    comprobar()
