"""Construir cada salida en el índice y revisar todos los relojes de los dos últimos cortes."""
from argparse import ArgumentParser
from collections import Counter

from control_rama_impar import inversas
from verificar_bloques import avanza
from verificar_enlace_previo import firme


def revisar(n, h):
    y, w = avanza(n, h)
    return {(m, j) for m, j, _ in inversas(y, w+2, h) if m < n}


def controlar(limite):
    casos = Counter()
    for s in range(limite+1):
        h = 23+s
        for resto in (1, 3):
            modulo = 1 << (s+2)
            objetivo = ((resto*3**s)%4) << s
            i = (objetivo-7165977)*pow(14348907, -1, modulo)%modulo
            for t in (i, i+modulo):
                n = 9426031+18874368*t
                x, w = avanza(n, h)
                assert not revisar(n, h-1)
                visitas = revisar(n, h)
                if resto == 1:
                    m = (8*n+7)//9
                    j = h+3
                    assert 9*m == 8*n+7 and visitas == {(m, j)}
                    assert firme(n, h)
                    if t == i and s <= 2:
                        print('s, N, M, H, j, altura', s, n, m, h, j, x)
                else:
                    m = 7165976+14348907*t
                    j = s+2
                    assert (m, j) in visitas and firme(n, h) == (s >= 2)
                assert avanza(m, j)[0] == x and n%589824 == 578671
                assert w == 14+s+int(resto == 1)
                casos[resto] += 1
    for u in range(256):
        if u%4 == 1:
            continue
        n = 4707439+4718592*u
        h = 20+u%2
        assert not revisar(n, h-1) and (avanza(n, h)[0], 0) in revisar(n, h)
        casos[0] += 1
    print('Índice máximo', limite, 'casos PI, PP, tempranos', casos[1], casos[3], casos[0])


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--limite', type=int, required=True)
    controlar(parser.parse_args().limite)
