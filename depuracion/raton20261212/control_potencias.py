"""Buscar una clase común y verificar dos formas de desplazar la altura."""
import argparse


def paso(x, cantidad):
    impares = 0
    for _ in range(cantidad):
        if x & 1:
            x = (3*x+1) >> 1
            impares += 1
        else:
            x >>= 1
    return x, impares


def datos(b, inicial, serie):
    filas = []
    for i in range(1, b+1):
        x, p = (3**i-1, i) if serie else (i, 0)
        a, peso = paso(x, inicial)
        assert a in (1, 2)
        filas.append((a, p+peso))
    return filas


def estados(filas, bit):
    resultado = set()
    for a, p in filas:
        u = a+(3**p)*bit
        resultado.add(((3*u+1)//2, p+1) if u%2 else (u//2, p))
    return resultado


def buscar(filas, k, w):
    """Prolongar los tres bits fijados. Cada poda usa una desigualdad de MargenOptimo."""
    def ampliar(actuales, v, j):
        if len(actuales) == 1:
            return v
        if j == k:
            return None
        for a, p in actuales:
            for b, q in actuales:
                if p > q+k-j or 6*(3**q*a-3**p*b) > (1 << (k-j))*3**p:
                    return None
        for bit in (0, 1):
            candidato = ampliar(estados(actuales, bit), v+(bit << j), j+1)
            if candidato is not None:
                return candidato
        return None

    for bit in range(3):
        filas = estados(filas, (w >> bit) & 1)
    return ampliar(filas, w, 3)


def logaritmo(c, w, k):
    assert c%8 == w%8
    i = 0
    for j in range(k-3):
        if (pow(9, i, 1 << (j+4))*c-w) % (1 << (j+4)):
            i += 1 << j
    assert (pow(9, i, 1 << k)*c-w) % (1 << k) == 0
    return i


def prueba(b, inicial, k, serie):
    filas = datos(b, inicial, serie)
    minimo = min(p for _, p in filas)
    distintas = {(a, p-minimo) for a, p in filas}
    modulo = 1 << k
    q = ((pow(9, 1 << (k-2), 1 << (2*k+1))-1) >> (k+1)) if serie else 1
    c = pow(3, minimo, modulo)*q % modulo
    w = buscar(distintas, k, c%8)
    assert w is not None
    i = logaritmo(c, w, k)
    h = inicial+4*i
    while h < modulo:
        h += modulo//2
    assert h.bit_length()-1 == k and h >= max(128, b)
    z = pow(9, (h-inicial)//4, modulo)*q % modulo
    # Verificación directa en semillas pequeñas, reconstruyendo la parte común.
    fichas = set()
    for n in range(1, b+1):
        x, p = (3**n-1, n) if serie else (n, 0)
        llegada(x, 8*k+10 if serie else 13*k+11)
        a, peso = paso(x+(3**p*z << inicial), inicial+k)
        fichas.add((a, p+peso))
    assert len(fichas) == 1
    if serie:
        assert 3*b <= 16*k+22
    a, p = fichas.pop()
    print(f'serie={int(serie)} b={b} h={h} k={k} z={z} w={w} a={a} peso={p}')
    return h


def llegada(x, tope):
    """Primera visita a 1, con control de cada prefijo incluido el último."""
    actual, peso = x, 0
    for m in range(tope+1):
        assert (1 << (5*m)) <= x**5 << (8*peso+2)
        if actual == 1:
            return m, peso
        if actual % 2:
            actual = 3*actual+1
            peso += 1
        actual //= 2
    raise AssertionError((x, tope))


def dispersion(longitud, tope, serie):
    centros = [llegada(3**i-1 if serie else i, tope)
               for i in range(1, longitud+1)]
    r = max(t for t, _ in centros)
    k = max(8, (2*r-1).bit_length())
    anchos = []
    for h in range(1 << k, (1 << k)+4):
        filas = datos(longitud, h, serie)
        bajo = alto = filas[0][1]
        plazo = 0
        for i, ((t, s), (a, q)) in enumerate(zip(centros, filas), 1):
            assert (a, q) == (1+(h-t)%2, i*serie+s+(h-t+1)//2)
            plazo = max(plazo, t)
            bajo, alto = min(bajo, q), max(alto, q)
            d = alto-bajo
            assert bajo > k+1
            if serie:
                assert plazo <= 8*d+10 and d <= 2*plazo+2
                assert 3*i <= 2*(plazo+1)
            else:
                assert plazo <= 18*d+16 and d <= plazo+1
            if plazo >= 140:
                assert 36*(d-3) >= plazo
        anchos.append(d)
    print(f'serie={int(serie)} longitudes 1…{longitud}, al final R={r} k={k} D={anchos}')


def directos(tope):
    verificados = 0
    for h in range(128, tope+1):
        k = h.bit_length()-1
        ref = paso((1 << h)+1, h+k)[0]
        for x in range(1, h+1):
            y = paso((1 << h)+x, h+k)[0]
            if y == ref:
                llegada(x, 13*k+11)
                verificados += 1
    print(f'Alturas 128…{tope}, {verificados} coincidencias individuales comprobadas.')


def cantidad(filas, v, k):
    posiciones = set()
    for a, p in filas:
        x, g = paso(a+3**p*v, k)
        posiciones.add((x, p+g))
    return len(posiciones)


def bloque(k, b, serie):
    # Por clases de altura. Para el segundo recorrido se usa el cociente
    # de cada altura o los enteros completos en la ventana ordinaria.
    modulo = 1 << k
    assert 7 <= k <= 12
    fijos = 0
    for d in range(4):
        filas = datos(b, 128+d, serie)
        s = 5 if serie else 1
        fijos += 2*sum(cantidad(filas, w, k) == 1 for w in range(s, modulo, 8))
    directos = 0
    for h in range(modulo, 2*modulo):
        if serie:
            q = (pow(9, 1 << (h-3), 1 << (h+k))-1) >> h
            directos += cantidad(datos(b, h, True), q, k) == 1
        else:
            directos += len({paso((1 << h)+x, h+k)[0]
                             for x in range(1, b+1)}) == 1
    assert fijos == directos
    print(f'serie={int(serie)} b={b} k={k} alturas con reunión={fijos}/{modulo}')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--bloques', type=int, nargs='+', required=True)
    lector.add_argument('--inicial', type=int, required=True)
    lector.add_argument('--directo', type=int, required=True)
    lector.add_argument('--prefijos', type=int, nargs=3, metavar=('ENTEROS', 'CIMAS', 'PASOS'),
                        required=True)
    lector.add_argument('--enteros', type=int, nargs=2, required=True)
    lector.add_argument('--exponentes', type=int, nargs=2, required=True)
    opciones = lector.parse_args()
    enteros, cimas, pasos = opciones.prefijos
    assert enteros >= 2 and cimas >= 3 and pasos > 0
    dispersion(enteros, pasos, False)
    dispersion(cimas, pasos, True)
    directos(opciones.directo)
    for k in opciones.bloques:
        bloque(k, 8, False)
        bloque(k, 4, True)
    for serie, (b, k) in enumerate((opciones.enteros, opciones.exponentes)):
        assert b >= 1 and k >= 3
        prueba(b, opciones.inicial, k, serie)


if __name__ == '__main__':
    principal()
