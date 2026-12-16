"""Certificados locales del plazo de cinco consultas del grafo."""
from argparse import ArgumentParser
from control_coste_acceso import preimagenes
from control_fechas_grafo import prefijo

# k: l, lado, fecha, i, j, sale por q, m, s, t, apoyo del lado opuesto
CASOS = {
    1221447: (978261, 'y', 29, 26, 13, False, 92963, 5, 0, (23,)),
    1505305: (1270101, 'y', 39, 26, 21, False, 652497, 0, 14, (7,)),
    1583331: (593749, 'x', 26, 3, 0, False, 380858, 0, 2, (25, 75231, 0)),
    1629095: (1374549, 'x', 36, 5, 0, False, 330637, 7, 13, (25, 696651, 4)),
    1913667: (1724245, 'y', 30, 27, 11, True, 737340, 5, 9, (10,)),
}


def sitio(a, i):
    return list(prefijo(a, i))[-1]


def aislado(k, l, a, b, H, con_q):
    # Búsqueda por anchura con distancias mínimas desde todo el conjunto.
    x, y, p, q = 9*k+2, 81*k+20, 9*l+2, 81*l+20
    dentro = set(prefijo(a, H)) | set(prefijo(p, H))
    if con_q:
        dentro.update(prefijo(q, H))
    else:
        assert dentro.isdisjoint(prefijo(q, H))
    assert dentro.isdisjoint(prefijo(b, H)) and 12*(min(dentro)+1) > x
    nivel = dentro
    vistos = dentro.copy()
    for j in range(H+1):
        hijos = set()
        for z in nivel:
            if (z+1)*2**(H-j) > (y+1)*3**(H-j):
                continue
            assert z % 9 != 2 or z >= x or z == p
            assert z % 81 != 20 or z >= y or (con_q and z == q)
            if j < H:
                hijos.update(preimagenes(z))
        nivel = hijos-vistos
        vistos.update(nivel)
    return len(vistos)


def comprobar(k):
    l, lado, H, i, j, con_q, m, s, t, opuesto = CASOS[k]
    x, y, p, q = 9*k+2, 81*k+20, 9*l+2, 81*l+20
    a, b = (x, y) if lado == 'x' else (y, x)
    assert 0 <= l < k and 0 <= m < k and m != l and max(i, j, s, t) <= H
    assert sitio(a, i) == sitio(p, j)
    z = sitio(q if con_q else p, H)
    assert z == sitio(81*m+20, s) and 12*(sitio(9*m+2, t)+1) <= x
    if len(opuesto) == 1:
        u, = opuesto
        assert u <= H and 12*(sitio(b, u)+1) <= x
    else:
        u, n, v = opuesto
        assert n < k and n != l and max(u, v) <= H
        assert sitio(b, u) == 81*n+20 and 12*(sitio(9*n+2, v)+1) <= x
    visitados = aislado(k, l, a, b, H-1, True)
    if con_q:
        detalle = ('sin arista de l, sitios revisados', aislado(k, l, a, b, H, False))
    else:
        assert H >= j and sitio(a, i+H-j) == z
        detalle = ('pasos desde el lado actual', i+H-j)
    print(k, 'plazo', H, 'contacto', sitio(a, i), 'salida', z, 'corte', sitio(9*m+2, t),
          'sitios revisados', visitados, *detalle)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--indices', type=int, choices=list(CASOS), nargs='+', required=True)
    for indice in parser.parse_args().indices:
        comprobar(indice)
