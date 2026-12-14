"""Guiones de Camaleonas, realizaciones positivas y coste exacto según el peso."""
from argparse import ArgumentParser


def paso(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def ciclos():
    fases = []
    for inicio, periodo in [(-1, 1), (-5, 3), (-17, 11)]:
        n = inicio
        for _ in range(periodo):
            assert n not in fases
            fases.append(n)
            n = paso(n)
        assert n == inicio
    return fases


def palabra(n, j):
    bits = []
    for _ in range(j):
        bits.append(n % 2)
        n = paso(n)
    return tuple(bits)


def todos_los_pesos(limite, tramos, fases):
    """El bit e de la celda q indica si se alcanzan q impares y e pares."""
    uno = [set() for _ in range(limite + 1)]
    for g in fases:
        q = 0
        for longitud, bit in enumerate(palabra(g, limite), 1):
            q += bit
            uno[q].add(longitud - q)
    anterior = [1] + [0] * limite
    total = 0
    for m in range(1, tramos + 1):
        actual = anterior.copy()
        for q in range(limite + 1):
            for r in range(q + 1):
                for e in uno[r]:
                    actual[q] |= anterior[q-r] << e
            actual[q] &= (1 << (limite-q+1)) - 1
            if m >= 2:
                cota = min(limite-q, 3*m + 4*(q//7) + (q%7)//3)
                assert actual[q] == (1 << (cota+1)) - 1, (m, q)
                total += limite-q+1
        anterior = actual
    return total


def minimo(bits, referencias):
    """Ensaya cada final sin usar congruencias ni la fórmula de los pesos."""
    optimos = [0] + [len(bits)+1] * len(bits)
    for t in range(len(bits)):
        for ref in referencias:
            for l, (a, b) in enumerate(zip(bits[t:], ref), 1):
                if a != b:
                    break
                optimos[t+l] = min(optimos[t+l], optimos[t]+1)
    return optimos[-1]


def realizar(bits):
    """Determina el representante en [0,2^j) levantando un bit por vez."""
    x = 0
    y = 0
    tres = 1
    for t, b in enumerate(bits):
        if y % 2 != b:
            x += 1 << t
            y += tres
        assert y % 2 == b
        y = paso(y)
        if b:
            tres *= 3
    assert palabra(x, len(bits)) == bits
    return x


def niveles(fases, k):
    """Construye testigos para los tres pesos y cuenta por palabras."""
    for u, q, m in [(654, 412, 3), (569, 378, 2), (449, 330, 2)]:
        j = u*k
        impares = q*k
        e = j-impares
        refs = [palabra(g, j) for g in fases]
        if u == 654:
            # A lo sumo m copias, sin elegir el orden por la fórmula de la cota.
            if k == 1:
                bits = palabra(-82, 412+4*58+4) + (0,)*6
            else:
                assert k == 21
                m = 46
                bits = palabra(-136, 11*(impares//7)) + (0,)*(3*m)
            assert 21*m >= 46*k and 21*(m-1) < 46*k
        else:
            ref = palabra(-136, j)
            corte = 0
            faltan = e
            while faltan:
                faltan -= 1-ref[corte]
                corte += 1
            bits = ref[:corte] + (1,)*(j-corte)
            assert all(sum(r) != impares for r in refs)
        assert len(bits) == j and sum(bits) == impares
        origen = realizar(bits)
        if origen % 3 == 0:
            origen += 1 << j
        assert origen % 3 and palabra(origen, j) == bits
        if k == 1:
            assert minimo(bits, refs) == m
        print(f'k={k}, j={j}, q={impares}, mínimo={m}, bits del testigo coprimo={origen.bit_length()}')


def primera_bajada(a):
    """Verifica todos los prefijos por vueltas y por divisiones finales."""
    q = 7*a
    potencia = 3**q
    j = potencia.bit_length()
    l = j-11*a
    m = 1+(l+2)//3
    v = 17*pow(potencia, -1, 1 << l) % (1 << l) + 17*(1 << l)
    n = (v << (11*a))-17
    assert n > 0 and v % 2 and (potencia*v-17) % (1 << l) == 0
    # Cada prefijo no vacío de una vuelta multiplica por más de uno.
    g = -17
    impares = 0
    for t in range(1, 12):
        impares += g % 2
        g = paso(g)
        assert 3**impares > 2**t
    assert g == -17 and impares == 7
    antes = potencia*v-17
    assert (antes >> l) < n < (antes >> (l-1))
    # Sólo −17 puede cubrir once pasos iniciales. Le impide seguir el primer cero.
    assert [z for z in ciclos() if palabra(z, 11) == palabra(-17, 11)] == [-17]
    assert all(1 in palabra(z, 4) for z in ciclos())
    assert palabra(-136, 3) == (0, 0, 0)
    assert 7*j+4 <= 11*q + 21*m
    if l % 3 == 0:
        assert 7*j+4 > 11*q + 21*(m-1)
    print(f'Primera bajada, a={a}, j={j}, q={q}, divisiones={l}, mínimo={m}, j−351m={j-351*m}')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--tramos', type=int, required=True)
    parser.add_argument('--realizar', type=int, required=True)
    parser.add_argument('--vueltas', type=int, required=True)
    args = parser.parse_args()
    assert args.hasta > 0 and args.tramos >= 2 and args.realizar > 0
    fases = ciclos()
    total = todos_los_pesos(args.hasta, args.tramos, fases)
    print(f'0≤j≤{args.hasta}, 2≤m≤{args.tramos}, combinaciones (j,q,m)={total}')
    casos = 0
    for j in range(args.realizar+1):
        for n in range(1 << j):
            assert realizar(palabra(n, j)) == n
            casos += 1
    print(f'Inversión de paridades, 0≤j≤{args.realizar}, 0≤n<2^j, orígenes={casos}')
    refs = [palabra(g, 70) for g in fases]
    guion = palabra(-82, 65) + (0,)*5
    n = realizar(guion)
    assert n == 29*2**65-82
    for x, esperado in [(27, 17), (n, 3), (n+2**70, 3)]:
        bits = palabra(x, 70)
        assert sum(bits) == 41 and minimo(bits, refs) == esperado
        print(f'j=70, q=41, x={x}, mínimo={esperado}')
    assert args.vueltas >= 1
    primera_bajada(args.vueltas)
    for k in (1, 21):
        niveles(fases, k)


if __name__ == '__main__':
    main()
