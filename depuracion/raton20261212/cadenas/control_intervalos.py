"""Verificación independiente con potencias de 3, rangos racionales y máscaras."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product

from control_dobles import construir


def sumar(u, v):
    return u[0]+v[0], u[1]+v[1]


def cajas(direcciones, lado):
    clases = {(0, 0)}
    for a, b, _ in direcciones:
        clases = {sumar(u, (a*i, b*i)) for u in clases for i in range(lado)}
    return clases


def pivotes(filas):
    base = {}
    for fila in filas:
        nueva = fila.copy()
        while nueva:
            j = min(nueva)
            valor = nueva[j]
            if j not in base:
                base[j] = {k: v/valor for k, v in nueva.items()}
                break
            for k, v in base[j].items():
                z = nueva.get(k, 0)-valor*v
                if z:
                    nueva[k] = z
                else:
                    nueva.pop(k, None)
        else:
            raise AssertionError('Forma dependiente')
    return set(base)


def formas(direcciones):
    inicio = 0
    for i, valor in enumerate(direcciones):
        if not i:
            yield [(1, None, i)]
        elif valor == direcciones[i-1]:
            yield [(1, None, i), (-1, None, i-1)]
        else:
            j = inicio-1
            inicio = i
            if j < 0:
                yield [(1, None, i)]
                continue
            yield [(1, i-1, i), (-1, j, i), (-1, i, i-1), (1, j, i-1),
                   (1, i, j), (-1, i-1, j)]


def fabricar(delta, tramo, fase):
    izquierda, derecha, tiempos, omitidos = [], [], [], []
    anterior = 0
    for i, actual in enumerate(delta):
        salto = actual-anterior
        bits = [int(salto < 0)]*abs(salto) if salto else [0, 1]
        izquierda.extend(bits)
        derecha.extend(1-v for v in bits)
        omitidos.append(len(bits))
        comunes = [(j*j+i*j+fase) % 5 % 2 for j in range(tramo+i)]
        izquierda.extend(comunes)
        derecha.extend(comunes)
        tiempos.append(len(izquierda))
        anterior = actual
    # La posición N se fija sólo para asegurar que no hubo reunión en N.
    x, p = construir(izquierda+[0])
    y, q = construir(derecha+[1])
    n = tiempos[-1]
    assert all(q[t]-p[t] == u for t, u in zip(tiempos, delta))
    z = []
    for t, u, d in zip(tiempos, [0]+tiempos[:-1], omitidos):
        assert (x[t]-y[t]) % 2
        assert (x[t]-y[t]) << (t-u-d) == 3**(p[t]-p[u+d])*(x[u+d]-y[u+d])
        z.append((x[t]-y[t]) * 3**(n-p[t]) << t)
    return z, p[n], sum(omitidos), max(x[0], y[0]).bit_length(), n


def parte_finita(z):
    assert z
    valor = abs(z)
    dos = valor & -valor
    valor //= dos
    tres = 1
    while valor % 3 == 0:
        valor //= 3
        tres *= 3
    return dos*tres


def ampliar(dirs, lado, escala, fase, tramo, cuenta):
    # Las partes variables de cada exponente son a*u+b*u².
    def exponente(par):
        return par[0]*escala+par[1]*escala**2

    m = len(dirs)
    f, g = cajas(dirs, lado), cajas(dirs, lado+1)
    assert f <= g and len(g) <= (lado+1)**m
    assert len(set(map(exponente, g))) == len(g)
    traslado = -min(map(exponente, g))
    delta = [exponente(v)+v[2] for v in dirs]
    assert all((dirs[i] == dirs[j]) == (delta[i] == delta[j])
               for i, j in product(range(m), repeat=2))
    z, p, total, b, n = fabricar(delta, tramo, fase)
    tres = Fraction(3)
    razones = [tres**v for v in delta]
    base = list(formas(dirs))
    reales = [sum(signo*(1 if j is None else razones[j])*z[i] for signo, j, i in fila)
              for fila in base]
    coste = 8*3**(4*total)*(n+1)
    valor = Fraction(1)
    for real, coordenada in zip(reales, z):
        valor *= Fraction(abs(real), parte_finita(coordenada))
    assert valor*4**p <= coste**m * 2**(2*b)*3**(total+p)
    vector = {(i, u): z[i]*3**(traslado+exponente(u)) for i, u in product(range(m), g)}
    filas = []
    for u in sorted(f):
        escala_fila = 3**(traslado+exponente(u))
        for i, fila in enumerate(base):
            nueva = Counter()
            for signo, j, k in fila:
                v = (0, 0, 0) if j is None else dirs[j]
                destino = k, sumar(u, v)
                nueva[destino] += signo*tres**v[2]
            nueva = {k: v for k, v in nueva.items() if v}
            assert sum(c*vector[k] for k, c in nueva.items()) == escala_fila*reales[i]
            assert parte_finita(vector[i, u]) == escala_fila*parte_finita(z[i])
            filas.append(nueva)
    elegidos = pivotes(filas)
    assert len(elegidos) == m*len(f)
    resto = set(vector)-elegidos
    assert len(resto) == m*(len(g)-len(f))
    assert len(pivotes(filas+[{k: Fraction(1)} for k in resto])) == m*len(g)
    cuenta['pares_construidos'] += 1
    cuenta['filas_interiores'] += len(filas)
    cuenta['proyecciones'] += len(resto)
    cuenta['rangos_completos'] += 1
    cuenta['max_dimension'] = max(cuenta['max_dimension'], len(vector))
    cuenta['nulas'] += reales.count(0)
    # Dos escalas distintas deben dar exactamente la misma matriz.
    return filas


def cubrir(mascara, ancho):
    inicios = []
    while mascara:
        u = (mascara & -mascara).bit_length()-1
        inicios.append(u)
        mascara &= ~(((1 << ancho)-1) << u)
    return inicios


def comprobar_mascaras(n, cuenta):
    limite = (1 << n)-1
    for ancho in range(1, n+2):
        # Todas las uniones de intervalos, con inicios arbitrarios.
        optimo = [n+1]*(1 << n)
        optimo[0] = 0
        for u in range(n):
            intervalo = (((1 << ancho)-1) << u) & limite
            for m in range(1 << n):
                optimo[m | intervalo] = min(optimo[m | intervalo], optimo[m]+1)
        for i in range(n):
            for m in range(1 << n):
                optimo[m] = min(optimo[m], optimo[m | (1 << i)])
        for m in range(1 << n):
            inicios = cubrir(m, ancho)
            r = len(inicios)
            assert r == optimo[m] and m.bit_count() <= r*ancho
            cuenta['mascaras'] += 1
            for t in range(n+1):
                prefijo = m & ((1 << max(0, t-ancho))-1)
                assert optimo[prefijo]+optimo[m >> t] <= r
                giro = ((m >> t) | (m << (n-t))) & limite
                assert optimo[giro] <= 2*r
                assert optimo[(m ^ (m >> t)) & ((1 << (n-t))-1)] <= 2*r
                cuenta['cortes_y_giros'] += 1


def ejecutar(bits, lado, tramo):
    if not __debug__ or not (2 <= bits <= 15 and 1 <= lado <= 3 and tramo > 0):
        raise ValueError('Activar comprobaciones, bits entre 2 y 15, lado de 1 a 3, tramo positivo')
    casos = [
        [(0, 0, 1), (0, 0, 1), (0, 0, -1), (0, 0, 0), (0, 0, 1)],
        [(1, 0, 0), (-1, 0, 0), (1, 0, 0), (1, 0, 1), (0, 0, 0)],
        [(0, 0, 0), (1, 0, 0), (1, 0, 0), (0, 1, 1), (-1, 0, 0)],
        [(1, 0, 1), (0, 1, -1), (1, 1, 0), (0, 0, 1), (0, 1, -1)],
    ]
    cuenta = Counter()
    for caso, signo in product(casos, [1, -1]):
        dirs = [tuple(signo*i for i in d) for d in caso]
        for l in range(1, lado+1):
            primera = ampliar(dirs, l, 13, 0, tramo, cuenta)
            segunda = ampliar(dirs, l, 17, 1, tramo, cuenta)
            assert primera == segunda
            cuenta['matrices_iguales'] += 1
    comprobar_mascaras(bits, cuenta)
    print('Bits', bits, 'lado máximo', lado, 'tramo inicial común', tramo)
    for clave, valor in sorted(cuenta.items()):
        print(clave, valor)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--bits', type=int, required=True)
    parser.add_argument('--lado', type=int, required=True)
    parser.add_argument('--tramo', type=int, required=True)
    opciones = parser.parse_args()
    ejecutar(opciones.bits, opciones.lado, opciones.tramo)
