"""Revisar la identidad de las ventanas y la aritmética de los giros con enteros."""
from argparse import ArgumentParser
from math import gcd, prod


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def afin(valores, i, d):
    # Se calcula el término independiente sin usar la diferencia de las fases.
    b = 0
    p = 0
    for j in range(d):
        if valores[i+j] % 2:
            p += 1
            b = 3*b+(1 << j)
    return 3**p-(1 << d), b


def comprobar_ventanas(origenes, ancho, pasos):
    abiertos = cerrados = prefijos = errores = nulos = 0
    negativos = positivos = parciales = 0
    for x in range(1, origenes+1):
        valores = [x]
        for _ in range(pasos+ancho):
            valores.append(paso(valores[-1]))
        for d in range(1, ancho+1):
            corte = next((i for i in range(pasos+1) if valores[i] == valores[i+d]), pasos+1)
            if corte <= pasos:
                cerrados += 1
            else:
                abiertos += 1
            if not corte:
                continue
            n = corte-1
            fallos = [i for i in range(n) if (valores[i]-valores[i+d]) % 2]
            datos = [afin(valores, i, d) for i in range(n+1)]
            e = prod(datos[i][0] for i in [0]+[j+1 for j in fallos])
            assert e % 2 == 1
            assert 0 < abs(e) <= 3**(d*(len(fallos)+1))
            prev = None
            suma = 0
            terminos = []
            q = 0
            for i, (den, b) in enumerate(datos):
                assert 0 < abs(den) <= 3**d and 0 <= b <= 3**d-2**d
                assert e % den == 0
                y = e*valores[i]+(e//den)*b
                assert y and y == (e//den)*2**d*(valores[i+d]-valores[i])
                negativos += y < 0
                positivos += y > 0
                if not i:
                    suma = y
                    terminos.append((0, 0, y))
                else:
                    paridad = valores[i-1] % 2
                    q += paridad
                    error = 2*y-3**paridad*prev
                    if (i-1) in fallos:
                        errores += 1
                        nulos += error == 0
                        assert error % (2 << d) == 1 << d
                        assert abs(error) <= 6*abs(e)*3**d
                        terminos.append((i-1, q, error))
                    else:
                        assert datos[i-1][0] == den and not error
                    suma = 3**paridad*suma+(error << (i-1))
                assert suma == y << i
                prefijos += 1
                prev = y
            assert suma == sum((a << i)*3**(q-p) for i, p, a in terminos)
            if x <= 128 and d <= 8:
                # Para los primeros ocho pasos se comprueban todas las subsumas.
                # Los términos llevan la misma potencia ternaria extra del sufijo.
                sumas = [0]
                for i, p, a in terminos:
                    if i >= 8:
                        break
                    valor = a*3**(q-p) << i
                    otras = [v+valor for v in sumas]
                    assert 0 not in otras
                    parciales += len(otras)
                    sumas.extend(otras)
            r = len(terminos)
            assert r == len(fallos)+1
            precio = prod(max(1, abs(a)) for _, _, a in terminos)
            assert precio <= 2**(x.bit_length()+r*(3+2*d*(r+1)))
    print(f'Comparaciones hasta {pasos} pasos | abiertas {abiertos} | reunión {cerrados}')
    print(f'Prefijos sin reunión {prefijos} | normal positivo {positivos} | negativo {negativos}')
    print(f'Subsumas no vacías controladas {parciales}')
    print(f'Discrepancias {errores} | correcciones nulas en ellas {nulos}')


def rotar(palabra, n, h):
    h %= n
    return (palabra >> h) | ((palabra % (1 << h)) << (n-h))


def comprobar_palabras(limite):
    giros = casos = vueltas = 0
    for n in range(2, limite+1):
        for palabra in range(1 << n):
            distancias = [(palabra ^ rotar(palabra, n, i)).bit_count() for i in range(n)]
            for h in range(1, n):
                giros += 1
                orden = n//gcd(n, h)
                s = distancias[h]
                assert s % 2 == 0
                for t in range(1, orden+1):
                    casos += 1
                    d = min(t*h % n, (-t*h) % n)
                    assert distancias[d] == distancias[t*h % n] <= t*s
                    assert (d == 0) == (t == orden)
                    if d == 0:
                        vueltas += 1
    print(f'Palabras circulares de 2 a {limite} bits | giros {giros} | múltiplos {casos} | retornos {vueltas}')


def comprobar_escalas():
    casos = 0
    for a in range(2, 65):
        r = 3*a*a
        for s in list(range(82, 1025))+[r-1, r, r+1, r*r+2]:
            if s < 82:
                continue
            assert 3*((a*s)//r) <= s//a
            assert (65*(s//2)+40)//41 <= s
            assert 15*s+((a+1)//2)*s+2 <= (17+a)*s
            casos += 1
    for b in range(4097):
        # Las dos cotas se verifican después de elevar dos y tres a enteros.
        nuevo = (3**b).bit_length()
        assert 3*b <= 2*nuevo and 2**(nuevo+2) <= 3**(b+2)
    print(f'Escalas de orden {casos} | redondeos exactos para 0 a 4096 bits')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for nombre in ['origenes', 'ancho', 'pasos', 'palabras']:
        parser.add_argument('--'+nombre, type=int, required=True)
    args = parser.parse_args()
    if min(vars(args).values()) < 1 or args.palabras < 2:
        parser.error('Se requieren parámetros positivos y al menos dos bits.')
    print(f'Orígenes de 1 a {args.origenes} | desplazamientos de 1 a {args.ancho}')
    comprobar_ventanas(args.origenes, args.ancho, args.pasos)
    comprobar_palabras(args.palabras)
    comprobar_escalas()
