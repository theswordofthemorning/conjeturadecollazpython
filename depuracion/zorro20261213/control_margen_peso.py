"""Separación relativa y extremos de las colas de Tritonas."""
from argparse import ArgumentParser
from collections import Counter

from control_reserva import por_pares


def por_pasos(G, M):
    # b es el exponente ya asignado a la parte final, x su origen.
    cuentas = Counter()
    entradas = set()
    maxima = 0

    def visita(x, n, b, raiz):
        nonlocal maxima
        if raiz:
            entradas.add((x, n, b))
        maxima = max(maxima, n)
        q = G-b
        a = M*3**b
        h = 2**n
        assert abs(a*x-M*h) >= h
        if a*x+h <= M*h:
            cuentas['inferior'] += 1
        elif (M+1)*h*2**q+a*3**q <= a*(x+1)*2**q:
            cuentas['superior'] += 1
        else:
            assert q > 0
            cuentas['interior'] += 1
            visita(2*x, n+1, b, False)
            if x % 3 == 2:
                visita((2*x-1)//3, n+1, b+1, True)

    for b in range(1, G+1):
        visita(1, 0, b, True)
    return cuentas, maxima, entradas


def por_impares(G, M):
    # Una cadena de s pasos pares conserva la desviación relativa.
    # Enumerar sólo los s que admiten otro impar antes del corte.
    pendientes = [(1, 0, b) for b in range(1, G+1)]
    entradas = set()
    while pendientes:
        w, n, b = pendientes.pop()
        entradas.add((w, n, b))
        error = 3**b*w-2**n
        assert M*abs(error) >= 2**n
        if error < 0 or b == G or w % 3 == 0:
            continue
        q = G-b
        s = 1 if w % 3 == 1 else 0
        limite = M*(3**G-3**b*2**q)
        while (M*error-2**n)*2**(q+s) < limite:
            y, resto = divmod(w*2**(s+1)-1, 3)
            assert resto == 0 and y % 2 == 1
            pendientes.append((y, n+s+1, b+1))
            s += 2
    return entradas


def extremos(largo):
    # Exigir sólo exceso y resto, sin ninguna hipótesis de proporcionalidad.
    minimos = {}
    exceso = [0]*(150016 if largo else 77032)
    for w in range(1, len(exceso)):
        x, p = w, 0
        while x >= w and x != 1:
            if x % 2:
                x = (3*x+1)//2
                p += 1
            else:
                x //= 2
                p -= 1
        exceso[w] = p+exceso[x]
        assert exceso[w] == por_pares(w)
        d = exceso[w]-2
        if d >= 33 and (w+pow(2, d, 3)) % 3 == 2:
            for inferior in ((33, 35, 37) if largo else (33, 35)):
                if d >= inferior:
                    minimos.setdefault(inferior, (w, d))
    if largo:
        assert minimos.pop(37) == (150015, 37)
        print('Primer w y d para d≥37', 150015, 37)
        for k in (134, 135):
            print('Máximo de w por pendiente para d≥37 y k', k, 4**k//(3**(k+1)*2**37))
    assert minimos == {33: (60975, 33), 35: (77031, 35)}
    print('Primer w y d para d≥33 y d≥35', *minimos.values())
    print('Mínimo de W', 60975*2**33)
    for k in (127, 128):
        print('Máximo de w por pendiente para d≥35 y k', k, 4**k//(3**(k+1)*2**35))


def verificar(G, bits):
    M = 2**bits
    cuentas, maxima, entradas = por_pasos(G, M)
    assert entradas == por_impares(G, M)
    print('G y denominador del margen', G, M)
    print('Sitios y profundidad máxima', sum(cuentas.values()), maxima)
    print('Interiores y cortes inferior y superior',
          cuentas['interior'], cuentas['inferior'], cuentas['superior'])
    print('Raíces y entradas tras impar, por dos recorridos', len(entradas))
    if G == 36 and bits == 24:
        assert sum(cuentas.values()) == 232656 and maxima == 74
    if G == 38 and bits == 24:
        assert sum(cuentas.values()) == 372656 and maxima == 78
    extremos(G == 38)


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--peso', type=int, required=True)
    opciones.add_argument('--bits', type=int, required=True)
    args = opciones.parse_args()
    if not 1 <= args.peso <= 38 or args.bits < 24:
        opciones.error('Se requiere 1≤peso≤38 y bits≥24 para este certificado')
    verificar(args.peso, args.bits)
