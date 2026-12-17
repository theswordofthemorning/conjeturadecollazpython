"""Dos relojes y primer índice alternativo para la fila 19, con enteros."""
from argparse import ArgumentParser
from control_visita_siete import entradas, trayectoria


def relevo(t):
    assert t % 18 == 0
    return 64*(t//18)+2


def cadenas(maximo):
    aristas = mayor = 0
    for t in range(maximo+1):
        b = 23*t+18
        k = t
        pasos = 0
        while k % 18 == 0:
            a = relevo(k)
            x, p = trayectoria(9*a+7, 6)
            y, q = trayectoria(81*a+64, 5)
            assert (x[6], p[6]) == (trayectoria(9*k+7, 1)[0][1], 3)
            assert (y[5], q[5]) == (81*k+64, 2)
            assert 24*k+19 < 24*a+19 < 4*(24*k+19)
            assert 18*((a-2)//64) == k and a % 4 == 2
            k = a
            pasos += 1
        assert 9**pasos*(23*k+18) == 32**pasos*b
        assert b % (2*9**(pasos+1)) != 0
        if pasos:
            assert b % (2*9**pasos) == 0
        aristas += pasos
        mayor = max(mayor, pasos)
    print(f't=0..{maximo}, {aristas} enlaces con repeticiones, máximo {mayor} en adelante')


def primeros(radio, cifras, longitud):
    consultas = casos = 0
    for r in range(cifras+1):
        for v in range(radio+1):
            t = 2*3**(r+4)*v
            f = relevo(t)
            u = 9*t+7
            for i, sitio in enumerate(trayectoria(u, longitud)[0]):
                if (u+1) % 2**i:
                    break
                indices = []
                for x, j, w in entradas(sitio, 81*f+64, r+i+2):
                    if x % 9 == 7 and x <= 9*f+7:
                        indices.append(((x-7)//9, 'u', j, w))
                    if x % 81 == 64:
                        indices.append(((x-64)//81, 'y', j, w))
                previstos = [(t, 'u', i, i)]
                if i:
                    previstos.append((f, 'u', i+5, i+2))
                assert sorted(indices) == previstos, (t, f, i, indices)
                consultas += 1
            casos += 1
    print(f'r=0..{cifras}, t=2·3^(r+4)·v, v=0..{radio}, i≤{longitud}')
    print(f'{casos} orígenes con repeticiones y {consultas} consultas hasta el índice alternativo inclusive')


def ejemplo():
    for t, i, j in ((162, 19, 76), (578, 24, 81)):
        u = 9*t+7
        q = 24*t+19
        izquierda = trayectoria(4*q-2, i+11)[0]
        derecha = trayectoria(4*q-1, j+11)[0]
        assert (izquierda[5], derecha[5]) == (u, 9*u+1)
        assert izquierda[i+5:] == derecha[j+5:] == [20, 10, 5, 8, 4, 2, 1]
        print(f't={t}, desde {u} y {9*u+1} a 20 en {i} y {j} pasos, seis más hasta 1')


def destinos():
    valores = {1}
    candidatos = set()
    for e in range(6):
        candidatos.update(8*3**e-m for m in valores)
        cola = [2*m for m in valores]
        valores = set()
        while cola:
            m = cola.pop()
            valores.add(m)
            if (2*m+1) % 3 == 0:
                cola.append((2*m+1)//3)
    for b in (7, 16, 25, 64, 145, 226):
        camino = trayectoria(b, 74)[0]
        assert 1 in camino and max(camino) < 5468
        fechas = [d for d, x in enumerate(camino) if x in candidatos]
        assert fechas == {7: [0], 25: [5]}.get(b, [])
        print(f'B={b}, primera llegada a 1 en {camino.index(1)}, fechas candidatas {fechas}')


if __name__ == '__main__':
    parser = ArgumentParser()
    for clave in ('maximo', 'radio', 'cifras', 'longitud'):
        parser.add_argument('--'+clave, type=int, required=True)
    args = parser.parse_args()
    if min(vars(args).values()) < 0:
        parser.error('Los cuatro parámetros deben ser naturales.')
    ejemplo()
    destinos()
    cadenas(args.maximo)
    primeros(args.radio, args.cifras, args.longitud)
