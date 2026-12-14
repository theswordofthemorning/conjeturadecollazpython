"""Comprueba la recuperación de una salida de T por los últimos impares de una palabra."""
from argparse import ArgumentParser
from itertools import product

from control_cuenta_camaleonas import palabra, realizar
from control_fracciones_camaleonas import afin
from control_perfil_camaleonas import FILAS, centrar, comprobar_perfil, invertir
from control_rangos_camaleonas import historia
from control_tres_niveles import potencial

# Longitud descartada y número de dígitos ternarios, por unidad de escala.
RECORTES = {654: (93, 26), 569: (81, 39), 449: (46, 71)}


def reconstruir(palabra, e):
    """Usa sólo las distancias de los últimos e impares al final de la palabra."""
    if e == 0:
        return 0
    modulo = 3**e
    coeficiente = 1
    suma = 0
    for distancia, bit in enumerate(reversed(palabra), 1):
        if bit:
            suma += coeficiente*pow(2, -distancia, modulo)
            coeficiente *= 3
            if coeficiente == modulo:
                return suma % modulo
    raise ValueError('Faltan impares para recuperar los dígitos pedidos')


def comprobar_salidas(hasta):
    casos = exactos = fuera = 0
    for h in range(hasta+1):
        for palabra in product((0, 1), repeat=h):
            r = realizar(palabra) or 1 << h
            salida = historia(r, h)[0][-1]
            for t in range(h+1):
                sufijo = palabra[t:]
                _, resto = afin(sufijo)
                for e in range(sum(sufijo)+1):
                    modulo = 3**e
                    s = reconstruir(sufijo, e)
                    assert s == salida % modulo == reconstruir(palabra, e)
                    assert ((s << len(sufijo))-resto) % modulo == 0
                    casos += 1
                    if salida < modulo:
                        assert s == salida
                        for y in {0, 1, s, s-1, s+1, modulo-1}:
                            if 0 <= y < modulo:
                                enlaza = ((y << len(sufijo))-resto) % modulo == 0
                                assert enlaza == (y == salida)
                        exactos += 1
                    elif e:
                        assert s != salida
                        fuera += 1
    print(f'Longitudes 0..{hasta} | {casos} recortes con exponente | {exactos} salidas bajo el módulo')
    print(f'Fuera de la cota | {fuera} salidas distintas de su representante con exponente positivo')


def probar_filas(escalas):
    for fila in FILAS:
        u, q, d, w, _, _, limite = fila
        descarte, digitos = RECORTES[u]
        for k in escalas:
            j, h, t, e = u*k, u*k//2, descarte*k, digitos*k
            modulo = 3**e
            assert modulo > 1 << max(limite*k, 80)
            assert q*k-(j-h)-(q*t-1)//u >= e
            a, v = 5*k, 2*k-4
            n, peso = j-a, q*k-v
            prefijo = (0, 0, 1, 0, 1)*(k-2)+(0,)*10
            cola = tuple(((i+1)*peso)//n-(i*peso)//n for i in range(n))
            palabra = prefijo+cola
            y, _ = comprobar_perfil(palabra, a, fila, k)
            assert 3**(w*k)*y > 1 << (d*k+4*k//5)
            z = historia(y, h)[0][-1]
            assert sum(palabra[t:h]) >= e
            assert reconstruir(palabra[t:h], e) == z % modulo
            assert reconstruir(palabra[2*a//5:h], e) == z % modulo
            assert q*k-(j-h)-(2*(2*((d+2)*k)//5))//5 >= e
            # Prueba aparte de una salida pequeña real, sin exigir el perfil.
            xs = historia(1, j)[0]
            bits = tuple(x % 2 for x in xs[:-1])
            assert reconstruir(bits[t:h], e) == xs[h]
            assert tuple(x % 2 for x in historia(xs[h], j-h)[0][:-1]) == bits[h:]
            print(f'u={u} k={k} | h={h} | recorte={t} | E={e} | impares restantes={sum(palabra[t:h])} | segunda longitud={j-h}')


def probar_ventanas(exponentes):
    """Prueba las dos recuperaciones sobre prefijos inversos reales que terminan en el corte a."""
    _, tabla = potencial(243, 45)
    for m in exponentes:
        x = 1 << m
        a = 30000+120*m+4
        v = (2*a-768)//5
        assert 2*a-5*v == 768
        y = invertir(x, a, v, tabla)
        i, t = 3*a//8, 2*a//5
        bits = palabra(y, a)
        assert y < 1 << i and t-i >= a//40
        assert realizar(bits[:i]) == y
        assert reconstruir(bits[t:], m+1) == x
        print(f'Prefijo inverso | M={m} a={a} | bits de y={y.bit_length()} | i={i} t={t} | hueco={t-i}')


def separar_filtros():
    h, l, r, s = 5, 2, 1, 1
    xs = historia(r, h)[0]
    bits = tuple(x % 2 for x in xs[:-1])
    assert 2*l < h and max(r, s) < 1 << l
    assert abs(centrar(r-s, h)) < 1 << l
    assert reconstruir(bits, 2) == xs[-1] == 2 != s
    print('Borde independiente | h=5 L=2 r=s=1 | pasa la diferencia | salida reconstruida 2')


def main():
    parser = ArgumentParser()
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--escalas', type=int, required=True, nargs='+')
    parser.add_argument('--ventanas', type=int, required=True, nargs='+')
    args = parser.parse_args()
    if not __debug__ or args.hasta < 1 or min(args.escalas) < 2 or min(args.ventanas) < 0:
        parser.error('Usar Python sin -O con hasta ≥1 y escalas ≥2, ventanas ≥0')
    comprobar_salidas(args.hasta)
    probar_filas(args.escalas)
    probar_ventanas(args.ventanas)
    separar_filtros()


if __name__ == '__main__':
    main()
