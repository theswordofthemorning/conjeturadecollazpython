"""Clases de marca completas con defecto acotado, en el atajo T."""
import argparse
from collections import Counter
from hashlib import sha256

from control_extensiones import recorrido


def directa(b, plazo):
    x = (9**b-1)//8
    s = 0
    for t in range(plazo+1):
        if x == 1:
            return 4*b+2*s-t, t
        s += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    return None


def buscar(b, u, d, plazo, ancho, mascara, tabla, potencias):
    # Para llegar con defecto ≤d el peso total no puede superar (plazo+d)/2.
    x = u
    t, q = 0, 2*b
    limite = (plazo+d)//2
    while x > mascara and t+ancho <= plazo:
        # x≥2^ancho impide una visita a 1 antes de consumir el tramo.
        y, p = tabla[x & mascara]
        q += p
        if q > limite:
            return None
        x = y+potencias[p]*(x >> ancho)
        t += ancho
    while t < plazo and x != 1:
        if x % 2:
            q += 1
            x = 3*x+1
        x //= 2
        t += 1
    if x != 1 or 2*q-t > d:
        return None
    return 2*q-t, t


def censo(d, ancho, cotejo, muestras):
    assert d >= 4 and 1 <= ancho <= 20 and 0 <= cotejo <= (5*d-13)//4
    assert all(1 <= h <= d for h in muestras)
    tope = (5*d-13)//4
    plazo = 4*d-13
    tabla = [recorrido(x, ancho) for x in range(1 << ancho)]
    potencias = [3**s for s in range(ancho+1)]
    mascara = (1 << ancho)-1
    clases = {}
    u = 0
    huella = sha256()
    for b in range(1, tope+1):
        u = 9*u+1
        ficha = buscar(b, u, d, plazo, ancho, mascara, tabla, potencias)
        if b <= cotejo or b == tope or (ficha is not None and ficha[0] in muestras):
            valor = directa(b, plazo)
            assert ficha == (valor if valor and valor[0] <= d else None)
        if ficha is not None:
            h, t = ficha
            assert t+13 <= 4*h and 4*b+13 <= 5*h
            clases.setdefault(h, []).append((b, t))
            huella.update(f'{b} {h} {t}\n'.encode('ascii'))
    print(f'D≤{d}, índices 1…{tope}, plazo {plazo}.')
    print(f'Índices cubiertos {sum(map(len, clases.values()))}, clases no vacías {len(clases)}.')
    print(f'Índices sin clase en este rango de D: {tope-sum(map(len, clases.values()))}.')
    print('SHA256 de las filas b D t', huella.hexdigest())
    print('Tamaños y frecuencias', sorted(Counter(map(len, clases.values())).items()))
    mayor = max(clases, key=lambda h: len(clases[h]))
    print(f'Una clase máxima D={mayor}, desde {clases[mayor][0]} hasta {clases[mayor][-1]}.')
    for h in muestras:
        pares = clases.get(h, [])
        prueba = 4*h+h%2
        for b, _ in pares:
            x, s = recorrido((9**b-1)//8, prueba)
            assert x == 1 and 4*b+2*s == prueba+h
        print(f'D={h}, pares (b, primera visita) {pares}')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--defecto', type=int, required=True)
    lector.add_argument('--ancho', type=int, required=True)
    lector.add_argument('--cotejo', type=int, required=True)
    lector.add_argument('--muestras', type=int, nargs='+', required=True)
    opciones = lector.parse_args()
    censo(opciones.defecto, opciones.ancho, opciones.cotejo, opciones.muestras)


if __name__ == '__main__':
    principal()
