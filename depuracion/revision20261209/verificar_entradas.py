"""Certificados locales para el residuo 3/2, la cota por número de impares y la entrada 250817."""

from argparse import ArgumentParser
from array import array
from fractions import Fraction as F
from itertools import accumulate
from math import factorial, lcm
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verificar_minimos_pandas import CAPAS, cota_logaritmica, rejilla_y_capas
from verificar_residuo_dos import B, certificado_bajo
from verificar_tramo_medio import SUPERIOR, cobertura_intermedia, impares_acelerados


V = 3 << 31
X = 3 << 39
L = 1 << 35
CARPETA = Path(__file__).resolve().parent


def cobertura():
    with TemporaryDirectory(prefix="pandas_cobertura_") as temporal:
        exe = str(Path(temporal) / "cubrir")
        subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-pedantic",
                        str(CARPETA / "cubrir_mitades.cpp"), "-o", exe], check=True)
        def ejecutar(a, b, d, w):
            salida = subprocess.check_output([exe, *map(str, (a, b, d, w))], text=True)
            inicio, fin, profundidad, ancho, clases, base, individuales, impares, n = map(int, salida.split())
            assert (inicio, fin, profundidad, ancho) == (a, b, d, w)
            assert base + individuales == b-a
            return clases, base, individuales, impares, n

        # Intervalos desalineados y fronteras; el recorrido real hasta la primera
        # mitad puede consumir menos impares que el punto observado por el salto.
        for a, b, d, w in ((2, 3, 0, 3), (13, 179, 3, 5), (1001, 6325, 11, 4)):
            _, _, _, mayor, _ = ejecutar(a, b, d, w)
            assert max(impares_acelerados(n) for n in range(a, b)) <= mayor

        primera = ejecutar(SUPERIOR, V, 23, 12)
        segunda = ejecutar(SUPERIOR, V, 24, 11)
        assert primera == (53831, 6095134416, 334733616, 301, 2788008987)
        assert segunda == (131998, 6125091877, 304776155, 298, 4182013481)
        for fila in (primera, segunda):
            assert impares_acelerados(fila[-1]) <= fila[-2]
    return segunda[-2]


def pesos_con_descuento(m, j):
    # Peso integrado por capa, antes de multiplicar por 2^(-m).
    minimo = F(j, CAPAS)
    maximo = F(j+1, CAPAS)
    a = 1 << (m-3)
    por_clase = []
    for c in range(3):
        pesos = [F(0) for _ in range(8)]
        for i in range(24, 48):
            if i % 3 != c:
                fraccion = max(F(0), maximo - max(minimo, F(i*a-2, 3*X)))
                pesos[i%8] += F(8, i)*fraccion
        por_t = [F(0)] + list(accumulate(sorted(pesos, reverse=True)))
        # Contraste de los nueve máximos recorriendo todos los subconjuntos,
        # con un denominador común y sin suponer el orden de los pesos.
        den = lcm(*(w.denominator for w in pesos))
        enteros = [int(w*den) for w in pesos]
        sumas = [0]*256
        por_mascara = [0]*9
        for mascara in range(1, 256):
            bit = mascara & -mascara
            sumas[mascara] = sumas[mascara-bit]+enteros[bit.bit_length()-1]
            t = mascara.bit_count()
            por_mascara[t] = max(por_mascara[t], sumas[mascara])
        assert all(den*p == q for p, q in zip(por_t, por_mascara))
        por_clase.append(por_t)
    return [max(c[t] for c in por_clase) for t in range(9)]


def descuento_alto():
    ramas, terminaciones, primeros = rejilla_y_capas()
    pesos = {(m, j): pesos_con_descuento(m, j) for m in range(31, 39) for j in range(CAPAS)}
    conteos = {}
    for t in range(9):
        valores = [int(x == t) for x in terminaciones]
        for m in range(4, 39):
            if m >= 31:
                for j, primero in enumerate(primeros):
                    conteos[m, j, t] = valores[primero] if primero >= 0 else 0
            valores = [sum(valores[h] for h in par if h >= 0) for par in ramas]

    # Contraste hacia delante: cada prefijo de m-3 bits cae en un único grupo t.
    for j, primero in enumerate(primeros):
        activos = [0]*len(ramas)
        if primero >= 0:
            activos[primero] = 1
        for m in range(4, 39):
            if m >= 31:
                grupos = [0]*9
                for c, t in zip(activos, terminaciones):
                    grupos[t] += c
                assert grupos == [conteos[m, j, t] for t in range(9)]
            siguientes = [0]*len(ramas)
            for c, par in zip(activos, ramas):
                if c:
                    for h in par:
                        if h >= 0:
                            siguientes[h] += c
            activos = siguientes
    masa = sum(conteos[m, j, t]*w/(1 << m) for (m, j), fila in pesos.items()
               for t, w in enumerate(fila))
    return F(2, V//2-2) + F(V, V-2)*(F(65,V)+masa)


def exp_superior(t):
    assert 0 <= t < 1
    return sum(t**i/factorial(i) for i in range(7)) + t**7/factorial(7)/(1-t/8)


def cotejar_entradas(factor, maximo):
    # Censo de valores de entrada en [B/2,B), bajo peso uniforme sobre valores.
    # Los dos contadores de cada semilla quedan certificados por inducción fuerte.
    es, os = (array('H', [0])*B for _ in range(2))
    permitidas = 0
    total = 0
    for n in range(2, B):
        y, e, o = n, 0, 0
        while y >= n and e < 2000:
            if y % 2:
                y = 3*y+1
                o += 1
            y //= 2
            e += 1
        assert 0 < y < n
        es[n], os[n] = e+es[y], o+os[y]
        if n >= B//2 and n%3:
            num = 1 << es[n]
            den = 3**os[n]*n
            assert num*maximo.denominator <= den*maximo.numerator
            permitidas += 3*factor.numerator*num < 4*factor.denominator*den
            total += 1
    assert (es[250817], os[250817]) == (88, 44)
    assert total == 131072
    return permitidas, total


def cotejar_identidades():
    # Recorre tramos con extremos pares e impares y enlaces que cruzan el
    # corte de la función potencial en ambos sentidos. La penalización formal
    # por impar aquí es log(1+1/(3X)); permite comparar productos racionales.
    corte = 43
    factor = 1+F(1,3*corte)
    casos = set()
    for n in range(12, 230):
        x = n
        trayectoria = [x]
        for _ in range(18):
            y = (3*x+1)//2 if x%2 else x//2
            if y <= 2:
                break
            trayectoria.append(y)
            x = y
        acumulado = [F(1)]
        for x, y in zip(trayectoria, trayectoria[1:]):
            phi_x = F(x*(corte-2), (x-2)*corte)
            phi_y = F(y*(corte-2), (y-2)*corte)
            fisico = F(3*x+1,3*x) if x%2 else F(1)
            paso = fisico * max(1,phi_x)/max(1,phi_y) / (factor if x%2 else 1)
            if x >= corte or x%2 == 0:
                assert paso <= 1
            casos.add((x < corte, y < corte))
            acumulado.append(acumulado[-1]*paso)
        minima = list(reversed(list(accumulate(reversed(acumulado), min))))
        for i, x in enumerate(trayectoria[:-1]):
            if minima[i] < minima[i+1]:
                assert minima[i] == acumulado[i] and x%2 and x < corte
                assert all(minima[i+1]/minima[i] <= valor/acumulado[i] for valor in acumulado[i+1:])

        z, impares, pasos, defecto = trayectoria[-1], 0, 0, F(0)
        producto = F(1)
        for x in reversed(trayectoria[:-1]):
            pasos += 1
            if x%2:
                defecto += F(3**impares, 1 << pasos)
                impares += 1
                producto *= F(3*x+1, 3*x)
                assert F(3**impares*x, 1 << pasos) == z-defecto
                assert producto == z/(z-defecto)
    assert len(casos) == 4


def verificar():
    cotejar_identidades()
    impares = cobertura()
    assert V == 512*SUPERIOR and SUPERIOR == 32*B
    _, _, impares_inferiores = cobertura_intermedia()
    medio = F(9*impares, 3*SUPERIOR) + F(5*impares_inferiores, 3*B)
    alto = cota_logaritmica(31)
    assert alto < F(172, 1000)
    maximo, _ = certificado_bajo()
    assert cota_logaritmica(95) < F(1,32)
    assert maximo*exp_superior(F(1,32))*(1+F(1,300)) < F(4,3)
    factor = exp_superior(F(172,1000)+medio)
    assert factor*maximo < F(3,2)
    peaje = descuento_alto()
    assert peaje < F(537,10000)
    corta = maximo*exp_superior(F(537,10000) + F(L, 3*X) + medio)
    assert 1/corta - F(3,4) > F(1,4096)
    assert 2**7*3**17 < 4**17
    assert 7*(L//17) >= 14000000000 + 12
    permitidas, total = cotejar_entradas(factor, maximo)
    assert (permitidas, total) == (29644, 131072)
    print(f"Dos coberturas de [{SUPERIOR},{V}); presupuesto por bloque {impares} impares.")
    print(f"Residuo global <= {factor*maximo} < 3/2.")
    print(f"Presupuesto descontado {peaje} < 537/10000.")
    print(f"Hasta {L} impares en el tramo alto: 1/rho-3/4 > 1/4096.")
    print(f"Entradas coprimas cuyo producto completo queda <4/3 sin límite de pasos: {permitidas}/{total}.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    verificar()
