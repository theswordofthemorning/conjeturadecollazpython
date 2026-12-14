"""Primera cita de dos Mersenne con toda la familia anterior, sin cortar su reloj."""
import argparse

from control_extensiones import recorrido


def hasta_uno(x, limites, tope, ancho, tabla, potencias):
    menor, comun = limites
    registrado = None
    t = 0
    mascara = (1 << ancho)-1
    while t < tope:
        if x > max(limites) << ancho and t+ancho <= tope:
            y, s = tabla[x & mascara]
            x = y+potencias[s]*(x >> ancho)
            t += ancho
            continue
        if x == 1:
            return registrado, t
        assert x != menor
        if x == comun:
            assert registrado is None
            registrado = t
        x = (3*x+1)//2 if x % 2 else x//2
        t += 1
    assert x == 1
    return registrado, t


def comprobar(b, margen, tope, ancho):
    assert b > 1 and margen > 3 and tope >= margen and ancho > 0
    finales = []
    for f in (2*b-1, 2*b):
        y = (1 << f)-1
        anterior = recorrido(y, f+margen-1)[0]
        comun = recorrido(y, f+margen)[0]
        assert anterior > 2 and comun > 2
        finales.append((anterior, comun))
    assert finales[0] == finales[1]
    previo, comun = finales[0]
    # Cualquier sitio en una subida, sumado a uno, sólo tiene factores 2 y 3.
    for valor in (previo, comun):
        h = valor+1
        for primo in (2, 3):
            while h % primo == 0:
                h //= primo
        assert h > 1
    tabla = [recorrido(x, ancho) for x in range(1 << ancho)]
    potencias = [3**s for s in range(ancho+1)]
    citas = []
    mayor = (0, 0)
    u = 0
    for i in range(1, b):
        u = 9*u+1
        for e in (2*i-1, 2*i):
            cima = 3**e-1
            for j in range(3):
                assert cima not in finales[0]
                cima = (3*cima+1)//2 if cima % 2 else cima//2
            assert cima == u
        visita, pasos = hasta_uno(u, finales[0], tope-3, ancho, tabla, potencias)
        mayor = max(mayor, (pasos+3, i))
        if visita is not None:
            citas.append((i, visita+3))
    assert citas
    primero, plazo = citas[0]
    for e in (2*primero-1, 2*primero):
        assert recorrido((1 << e)-1, e+plazo)[0] == comun
        assert recorrido((1 << e)-1, e+plazo-1)[0] == 2*comun
    y = comun
    resto = 0
    while y != 1 and margen+resto < tope:
        y = (3*y+1)//2 if y % 2 else y//2
        resto += 1
    assert y == 1
    print(f'Exponentes {2*b-1},{2*b}. Desde la cima, en {margen-1} pasos sitio {previo}, '
          f'en {margen} sitio {comun}, en {margen+resto} sitio 1.')
    print(f'Exponentes 1…{2*b-2} hasta 1 sin visitar {previo}. '
          f'Máximo desde la cima={mayor[0]} en el índice {mayor[1]}.')
    print(f'Pares anteriores que alcanzan {comun}: {len(citas)}. '
          f'Primer par {2*primero-1},{2*primero}, pasos tras la cima={plazo}.')
    print(f'Menor plazo anterior desde la cima e índice: {min((p, i) for i, p in citas)}.')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--indice', type=int, required=True)
    lector.add_argument('--margen', type=int, required=True)
    lector.add_argument('--tope', type=int, required=True)
    lector.add_argument('--ancho', type=int, required=True)
    opciones = lector.parse_args()
    comprobar(opciones.indice, opciones.margen, opciones.tope, opciones.ancho)


if __name__ == '__main__':
    principal()
