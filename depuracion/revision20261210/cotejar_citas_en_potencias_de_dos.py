"""Escoge una misma potencia de dos alcanzable desde todas las clases indicadas."""
import argparse
from math import gcd, lcm

from cotejar_cruces_entre_progresiones import comprobar, cruce, factorizar_potencia
from cotejar_una_progresion_suficiente import paso


def orden_de_dos(q):
    valor, orden = 2 % q, 1
    while valor != 1 % q:
        valor = 2*valor % q
        orden += 1
    return orden


def logaritmo_ternario(valor, trits):
    modulo = 3
    k = int(valor % 3 == 2)
    orden = 2
    for _ in range(1, trits):
        modulo *= 3
        k = next(i for i in (k, k+orden, k+2*orden) if pow(2, i, modulo) == valor % modulo)
        orden *= 3
    return k, orden


def citas(clases, factor, bits_directos):
    q = 1
    for _, m in clases:
        _, impar = factorizar_potencia(m, 2)
        _, coprimo = factorizar_potencia(impar, 3)
        q = lcm(q, coprimo)
    periodo_q = orden_de_dos(q)
    v, _ = factorizar_potencia(periodo_q, 3)
    modulo = 3**(1+v)
    inicial = 3**v
    base = modulo-1
    base += modulo*((pow(2, inicial, q)-base)*pow(modulo, -1, q) % q)
    modulo *= q
    visitas = []
    for s, m in clases:
        lineas, j, palabra = cruce(base, modulo, s, m, factor)
        assert j == 0
        comprobar(lineas, j, palabra)
        visitas.append((lineas, palabra))
        modulo = lineas.paso_x
        base = lineas.x % modulo
    trits, otro = factorizar_potencia(modulo, 3)
    assert otro == q and base % (3**(1+v)) == 3**(1+v)-1
    k, periodo_tres = logaritmo_ternario(base, trits)
    comun = gcd(periodo_q, periodo_tres)
    assert (inicial-k) % comun == 0
    unidad = periodo_q//comun
    k += periodo_tres*((inicial-k)//comun * pow(periodo_tres//comun, -1, unidad) % unidad)
    periodo = lcm(periodo_q, periodo_tres)
    suelo = (max(lineas.x for lineas, _ in visitas)-1).bit_length()
    k += max(0, (suelo-k+periodo-1)//periodo)*periodo
    assert pow(2, k, modulo) == base and pow(2, periodo, modulo) == 1
    directos = 0
    for n in (k, k+periodo):
        for (s, m), (lineas, palabra) in zip(clases, visitas):
            assert pow(2, n, lineas.paso_x) == lineas.x % lineas.paso_x
            if n <= bits_directos:
                x = 1 << n
                t, resto = divmod(x-lineas.x, lineas.paso_x)
                assert resto == 0 and t >= 0
                a = lineas.sitio+t*lineas.paso_sitio
                assert a % m == s and 0 < factor*a < x
                for _ in palabra:
                    a = paso(a)
                assert a == x
                directos += 1
    fechas = [len(palabra) for _, palabra in visitas]
    exp = str(k) if k.bit_length() <= 48 else f'un entero de {k.bit_length()} bits'
    print(f'Clases {clases}; factor {factor}; Q={q}, orden={periodo_q}, C={1+v}, '
          f'L={trits}; h={fechas}; k inicial={exp}; {directos} caminos físicos a 2^k. '
          'Congruencias exactas comprobadas para dos exponentes.')


def familia_de_los_dos_restos():
    assert pow(2, 162, 243) == 1
    for k in (51, 213, 375):
        x = 2**k
        a, resto = divmod(32*x-85, 81)
        b, segundo = divmod(4*x-5, 9)
        assert resto == segundo == 0 and (a % 24, b % 12) == (3, 7)
        assert 0 < a < b and 2*b < x
        assert paso(paso(paso(a))) == b and paso(paso(b)) == x
    print('k=51 mod 162: (32·2^k−85)/81 y (4·2^k−5)/9 llegan en cinco y dos pasos. '
          'Período módulo 243 y casos k=51,213,375 verificados.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--listas', nargs='+', required=True, help='Cada lista es resto/modulo+resto/modulo.')
    ap.add_argument('--factor', type=int, required=True)
    ap.add_argument('--bits-directos', type=int, required=True)
    args = ap.parse_args()
    if args.factor < 1 or args.bits_directos < 0:
        ap.error('Se requieren factor positivo y presupuesto de bits no negativo.')
    familia_de_los_dos_restos()
    for lista in args.listas:
        clases = [tuple(map(int, par.split('/'))) for par in lista.split('+')]
        if any(len(par) != 2 or not 0 <= par[0] < par[1] for par in clases):
            ap.error('Cada par debe tener un resto reducido y módulo positivo.')
        citas(clases, args.factor, args.bits_directos)
