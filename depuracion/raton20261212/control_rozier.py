"""Atajo T en positivos, índices 0,...,j-1. Cotas exactas, sin logaritmos."""
import argparse
from fractions import Fraction


def razon(j, q, n):
    """Razón respecto de LBH con C=1. En los extremos se usa 0**0 = 1."""
    return Fraction(n * j * j**j, 2**j * q**q * (j-q)**(j-q))


def peso(n, j):
    total = 0
    for _ in range(j):
        total += n % 2
        n = (3*n + 1)//2 if n % 2 else n//2
    return total


def todos(hasta):
    anterior = bytes([0])
    sumar = bytes(range(1, 256)) + bytes([0])
    peor = None
    for j in range(1, hasta + 1):
        tabla = bytearray(1 << j)
        tabla[::2] = anterior
        tabla[1::2] = (anterior * 3)[2::3].translate(sumar)
        anterior = tabla
        if j < 2:
            continue
        for q in range(j + 1):
            n = tabla.find(bytes([q])) if q else 1 << j
            assert n > 0 and peso(n, j) == q
            candidato = (razon(j, q, n), j, q, n)
            if peor is None or candidato < peor:
                peor = candidato
        modulo = 1 << j
        un_par = [(-1 - (1 << k)*pow(3, -k, modulo)) % modulo for k in range(j)]
        assert len(set(un_par)) == tabla.count(j-1) == j
        assert all(tabla[n] == j-1 for n in un_par)
        assert 3*j*j*(min(un_par)+1) > 2*modulo
        if j in {22, hasta}:
            print(f'j={j}, |N|={j}, mínimo de N={min(un_par)}')
    valor, j, q, n = peor
    print(f'LBH C=1, todo q, 2≤j≤{hasta}, mínimo de la razón={valor} en j={j}, q={q}, n={n}')
    assert valor >= 1


def candidatos(residuo, k, hasta):
    """j≥2. Si 16^t≤j, fallar exige 8t ceros en los bits altos de a."""
    longitud = hasta - k
    for h in range(max(1, 2-k), min(longitud, 255-k)+1):
        yield h
    if hasta < 256:
        return
    datos = residuo.to_bytes((longitud+7)//8, 'little')
    t = 2
    inferior = 256
    while inferior <= hasta:
        superior = min(hasta+1, 16*inferior)
        if k < superior-1:
            ceros = bytes(t-1)
            primero = max(0, (inferior-k)//8 - (t-1))
            fin = (superior-1-k)//8
            lugar = datos.find(ceros, primero, fin)
            while lugar >= 0:
                h0 = 8*(lugar+t-1)
                for h in range(max(h0, inferior-k), min(h0+8, superior-k)):
                    yield h
                lugar = datos.find(ceros, lugar+1, fin)
        inferior *= 16
        t += 1


def certificar(j, k):
    """Reconstrucción independiente del residuo y de la terna entera."""
    l = j-k
    a = -pow(3, -k, 1 << l) % (1 << l)
    n = (a << k) - 1
    c = 3**k*a+1
    b, resto = divmod(c, 1 << l)
    assert resto == 0 and b > 0 and 0 < n < 1 << j
    assert 3*j*j*a <= 1 << (l+1)
    assert 6*k*l*a < 1 << l
    cifras = len(str(c)) if c.bit_length() <= 1800 else cifras_decimales(c)
    # Contraste exacto. Sólo la última columna se redondea para presentarla.
    numerador = n * j * j**j
    denominador = (1 << j) * (j-1)**(j-1)
    print(f'j={j}, k={k}, l={l}, cifras de c={cifras}, 6klA<2^l, '
          f'LBH C=1: {numerador >= denominador}, razón={numerador/denominador:.9f}', flush=True)
    return numerador >= denominador


def cifras_decimales(c):
    d = c.bit_length()*30103//100000 + 1
    while c < 10**(d-1):
        d -= 1
    while c >= 10**d:
        d += 1
    return d


def un_par_largo(hasta, cotejo):
    """Posición k del par. a = -3^(-k) módulo 2^(j-k), n+1 = 2^k a."""
    for n in (1, 2):
        for j in (2, 3):
            if peso(n, j) == j-1:
                assert razon(j, j-1, n) >= 1
    modulo = 1 << hasta
    tercio = modulo // 3
    residuo = modulo - 1
    ensayos = 0
    excepciones = []
    for k in range(hasta):
        longitud = hasta - k
        if k < cotejo:
            m = 1 << (cotejo-k)
            assert residuo % m == -pow(3, -k, m) % m
        for h in candidatos(residuo, k, hasta):
            j = k+h
            # Un bit alto no nulo excluye un fallo porque a ≥ 2^(h-b).
            b = (j*j).bit_length() - 1
            if h <= b or (residuo >> (h-b)) & ((1 << b)-1):
                continue
            a = residuo & ((1 << h)-1)
            ensayos += 1
            if 3*j*j*a <= 1 << (h+1):
                excepciones.append((j, k))
        if longitud > 1:
            modulo >>= 1
            tercio >>= 1
            cociente, resto = divmod(residuo & (modulo-1), 3)
            s = 1 if longitud % 2 else 2
            ajuste = (-resto * s) % 3
            residuo = cociente + ajuste*tercio + (resto + ajuste*s)//3
    print(f'Un par, 2≤j≤{hasta}, {hasta*(hasta+1)//2-1} palabras, {ensayos} comparaciones tras filtrar')
    print(f'Fallos de la cota estricta 3j²(n+1)>2^(j+1): {len(excepciones)}', flush=True)
    fallos = []
    for j, k in sorted(excepciones):
        if not certificar(j, k):
            fallos.append((j, k))
    print(f'Fallos de LBH C=1 con un par: {fallos}')


def main():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument('--todos', type=int, required=True)
    opciones.add_argument('--un-par', type=int, required=True)
    args = opciones.parse_args()
    if not 2 <= args.todos <= min(255, args.un_par):
        opciones.error('Se requiere 2 ≤ todos ≤ mín(255, un-par)')
    todos(args.todos)
    un_par_largo(args.un_par, args.todos)


if __name__ == '__main__':
    main()
