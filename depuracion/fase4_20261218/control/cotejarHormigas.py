"""Verificación independiente con dos enteros y filas de bytes."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path


def paso(x):
    return (3*x+1 if x % 2 else x)//2


def destino(k, d, a):
    # Valores positivos, también para las distancias negativas del remate.
    x = 2**21+a
    y = 3**k*x+d
    assert y > 0
    p, q = x % 2, k+y % 2
    if p <= q:
        return q-p, paso(y)-3**(q-p)*paso(x)
    return p-q, paso(x)-3**(p-q)*paso(y)


def muestra(filas, k, d, a, n, radio):
    h, c = destino(k, d, a)
    h2, c2 = destino(k, d+2, a)
    assert h2 == h
    salto = c2-c
    assert salto in (-3, 1, 3)
    if h >= len(filas):
        return None
    linea = filas[h]
    if radio:
        j = radio+c
        relleno = bytes([255])*(4*radio)
        base = relleno+linea+relleno
        j += len(relleno)
    else:
        j = c % n
        if salto < 0:
            j += 3*n
        base = linea*4
    salida = base[j:j+salto*n:salto]
    assert len(salida) == n
    return salida


def numero(datos):
    return int.from_bytes(datos, 'little')


def niveles(ruta, m, K, topes):
    n = 1 << m
    datos = ruta.read_bytes()
    assert len(datos) == (K+1)*n
    print('Huella', sha256(datos).hexdigest())
    filas = [datos[i*n:(i+1)*n] for i in range(K+1)]
    if topes is not None:
        assert max(filas[0]) <= topes[0] and all(max(l) <= topes[1] for l in filas)
    return filas


def potencial(ruta, p, q, m, K, topes):
    n = 1 << m
    filas = niveles(ruta, m, K, topes)
    assert topes[1]+2*q <= 127
    unidad = numero(bytes([1])*n)
    for k, fila in enumerate(filas):
        for par in (0, 1):
            origen = numero(fila[par::2]*2)
            union = 0
            for a in (0, 1):
                hija = muestra(filas, k, par, a, n, 0)
                if hija is None:
                    continue
                b = (3**k*a+par) % 2
                # Cada byte restado queda entre 0 y 255. Por tanto no hay
                # préstamos entre columnas. El bit alto atestigua el signo.
                union |= origen+(128+2*p-q*(a+b))*unidad-numero(hija)
            assert union & (128*unidad) == 128*unidad, (k, par)
    print('Potencial válido', p, q, 'casos', 2*n*(K+1))
    return filas


def cierre(ruta):
    R = 2**18
    filas = niveles(ruta, 19, 6, None)
    assert sum(t.count(0) for t in filas) == 1 and filas[0][R] == 0
    assert all(max(set(t)-{255}) <= 23 for t in filas)
    for k, fila in enumerate(filas):
        for par in (0, 1):
            sucesoras = [muestra(filas, k, par-R, a, R, R) for a in (0, 1)]
            base = fila[par::2]
            vivo = numero(base.translate(bytes(int(v == 0) for v in range(256))))
            for h in range(1, 24):
                lectura = bytes(int(v < h) for v in range(256))
                for hija in sucesoras:
                    if hija:
                        vivo |= numero(hija.translate(lectura))
                assert vivo == numero(base.translate(bytes(int(v <= h) for v in range(256))))
    cantidad = 0
    for k, fila in enumerate(filas):
        b = 123000 // 3**((6-k)//2)
        plazo = max(fila[R-b:R+b+1])
        assert plazo <= 23
        cantidad += 2*b+1
        print('Último tramo', k, b, plazo)
    for h in range(13):
        d = 0
        while (d+1)**5*3**h <= 32**h:
            d += 1
        assert max(filas[0][R-d:R+d+1]) <= h+10
    assert 243**5*32**13 <= 114500**5*3**13
    assert 37*3**8 <= 29*8500 and 114500+8500 == 123000
    print('Estados del último tramo', cantidad, 'y los trece plazos iniciales')
    return filas


def main(args):
    potencial(args.quinto, 1, 5, 17, 6, (20, 24))
    cierre(args.final)
    if args.largo:
        potencial(args.largo, 3, 16, 20, 12, (80, 80))
        assert 3**5 < 2**8
        assert 3**15 < 2**24
        assert (3**3)*8**16 < (5*2)**16
        assert 3**17 < (2*5700)**2
        assert 16*3+8*5700 <= 3*16000
        assert (16000*3**6+3**12)**5*3**35 <= 32**35


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--quinto', type=Path, required=True)
    p.add_argument('--final', type=Path, required=True)
    p.add_argument('--largo', type=Path)
    main(p.parse_args())
