"""Tres reuniones de la fila 19, con relojes independientes y aritmética entera."""
from argparse import ArgumentParser
from control_visita_siete import entradas, trayectoria


def extremos(t):
    return 9*t+7, 81*t+64


def indices(m):
    return 64*m-1, 384*m-2


def omitido(t):
    return t % 36 == 0 or t % 128 == 56 or t % 8192 == 3842


def rutas(maximo):
    usados = set()
    origenes = total = 0
    for t in range(56, maximo+1, 128):
        origenes += 1
        u, y = extremos(t)
        z = u+1
        d = 0
        while z % 128 == 0:
            m = z//128
            k, l = indices(m)
            assert t < k < l and k not in usados and l not in usados
            usados.update((k, l))
            assert all(i % 64 != 2 and i % 18 and not omitido(i) for i in (k, l))
            a, b = extremos(k)
            c, e = extremos(l)
            assert trayectoria(u, d+2)[0][-1] == trayectoria(a, 1)[0][-1] == 288*m-1
            assert trayectoria(y, d+5)[0][-1] == trayectoria(c, 5)[0][-1] == 324*m-1
            assert trayectoria(b, 6)[0][-1] == trayectoria(e, 7)[0][-1] == 19683*m-61
            if t == 56:
                print(f't={t}, d={d}, m={m}, K={k}, L={l}, sitios {288*m-1}, {324*m-1}, {19683*m-61}')
            total += 1
            z = 3*z//2
            d += 1
        assert 2**d*z == 3**d*(u+1) and z % 128 == 64
    print(f't≤{maximo}, {origenes} orígenes, {total} rutas, {len(usados)} índices distintos')


def asignacion(maximo):
    imagenes = set()
    cantidad = [0, 0, 0]
    for t in range(maximo+1):
        if t % 128 == 56:
            cantidad[0] += 1
            destinos = indices((9*t+8)//128)
        elif t % 8192 == 3842:
            cantidad[1] += 1
            a = 18*((t-2)//64)
            assert a % 36 == (9*a+8) % 256 == 0
            destinos = indices(3*((9*a+8)//256))
        elif t % 36 == 0:
            cantidad[2] += 1
            destinos = (64*(t//18)+2,)
        else:
            assert not omitido(t)
            continue
        for i in destinos:
            assert not omitido(i) and i not in imagenes
            assert 24*t+19 < 24*i+19 < 32*(24*t+19)
            imagenes.add(i)
    print(f'Asignaciones hasta {maximo}, por caso {cantidad}, {len(imagenes)} destinos sin colisión')


def primer_contacto(radio, cifras, longitud):
    for b in (34, 307):
        camino = trayectoria(b, 26)[0]
        assert 1 in camino and max(camino) < 1823
        fechas = [d for d, x in enumerate(camino) if x in (7, 22, 68, 69, 208, 210, 632, 636, 637)]
        assert fechas == ([] if b == 34 else [15])
    casos = consultas = 0
    for r in range(cifras+1):
        for v in range(1, radio+1):
            t = 4*3**(r+4)*v
            f = 64*(t//18)+2
            k = 9*t//2+3
            u, _ = extremos(t)
            a, b = extremos(k)
            casos += 1
            for i, sitio in enumerate(trayectoria(u, longitud)[0]):
                if (u+1) % 2**i:
                    break
                visitas = []
                for x, j, w in entradas(sitio, b, r+i+2):
                    if x % 9 == 7 and x <= a:
                        visitas.append(((x-7)//9, 'u', j, w))
                    if x % 81 == 64:
                        visitas.append(((x-64)//81, 'y', j, w))
                previstas = [(t, 'u', i, i)]
                if i >= 1:
                    previstas.append((f, 'u', i+5, i+2))
                if i >= 2:
                    previstas.append((k, 'u', i-1, i-2))
                assert sorted(visitas) == previstas, (t, i, visitas)
                consultas += 1
    print(f'r=0..{cifras}, t=4·3^(r+4)·v, v=1..{radio}, i≤{longitud}')
    print(f'{casos} orígenes con repeticiones y {consultas} árboles inversos hasta K inclusive')


if __name__ == '__main__':
    opciones = ArgumentParser(description=__doc__)
    for nombre in ('maximo', 'radio', 'cifras', 'longitud'):
        opciones.add_argument('--'+nombre, type=int, required=True)
    args = opciones.parse_args()
    if min(args.maximo, args.cifras, args.longitud) < 0 or args.radio < 1:
        opciones.error('Los límites deben ser no negativos y el radio positivo.')
    rutas(args.maximo)
    asignacion(args.maximo)
    primer_contacto(args.radio, args.cifras, args.longitud)
