"""Aritmética del ZIP a partir de sus fórmulas impresas. No importa sus programas.
Los lemas externos que relacionan la caminata con las órbitas son premisas.
"""
from argparse import ArgumentParser
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
import re

getcontext().prec = 36


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def comprobar(pre):
    filas = {}
    for linea in (pre/'cotas.txt').read_text().splitlines():
        if re.match(r'^[0-9]{3} ', linea):
            r, techo, ancho, lean, redondeada, exacta = linea.split()
            filas[int(r)] = (int(techo), int(ancho), Fraction(lean)/100,
                             redondeada,exacta)
    assert len(filas) == 9
    print('Aritmética condicional de las nueve filas del paquete')
    print('R,porcentaje_publicado,porcentaje_a_partir_de_la_formula')
    caminos = [1]
    for longitud in range(1,637):
        # Coordenada de la fila = cantidad de impares. Leemos sólo las alturas positivas.
        altura_minima = (27*longitud)//43+1
        derecha = caminos+[0]
        izquierda = [0]+caminos
        caminos = [0]*altura_minima + [derecha[i]+izquierda[i]
            for i in range(altura_minima,longitud+1)]
        r = longitud+4
        if r not in filas:
            continue
        techo,ancho,publicada,redondeada,exacta = filas[r]
        suma = sum((43*i-27*longitud+27)*c for i,c in enumerate(caminos))
        precio = Fraction(suma, 11*2**(longitud-1))
        assert techo-1 < precio*10**16 <= techo
        assert ancho == 33590 + max(622-r,0)+max(38965186-17600*r,0)//328
        def formula(p):
            return 1-Fraction(1208+ancho*48200*5*494*p,4315200)
        baja = formula(Fraction(techo,10**16))
        alta = formula(precio)
        assert publicada < baja <= alta
        assert f'{decimal(100*baja):.10f}' == redondeada
        assert f'{decimal(100*alta):.10f}' == exacta
        print(r,decimal(100*publicada),decimal(100*alta),sep=',')
    assert filas[565][2] == Fraction(99901,100000)
    assert filas[640][2] == Fraction(999671,1000000)
    libre = Fraction(10601305212,2*6**14)
    for r in (565,640):
        print('Cota condicional en el piloto para R',r,decimal(100*(1-libre*(1-filas[r][2]))))
    fuentes = (pre/'fuentes565.sha256').read_text().splitlines()
    assert len(fuentes)==1579
    assert all(re.fullmatch(r'[0-9a-f]{64}  [^ ]+\.lean',l) for l in fuentes)
    nombres = [l.split()[1] for l in fuentes]
    assert len(set(nombres))==1579
    assert 'Level/Descent/Thresholds/Visits.lean' in nombres
    print(len(nombres),'rutas de fuentes distintas en el manifiesto externo')
    h = 8176
    k = 5153
    assert 12289**5168 < 2**8192 * 4096**5168
    assert 10**121 * 4**h < 5**k * 3**(h-k)
    # Se recorre la cola desde el extremo de peso h, por la simetría binomial.
    total = coeficiente = 1
    for i in range(1,h-k+1):
        coeficiente,resto = divmod(coeficiente*(h-i+1),i)
        assert resto==0
        total += coeficiente
    f = Fraction(total,2**h)
    print('Fracción de t retenida por el filtro de peso',decimal(f))
    print('Fracción sobre los naturales para la unión de los 6800 residuos',decimal(f*6800/589824))
    assert 0 < f < Fraction(1,10**123)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O')
    p = ArgumentParser()
    p.add_argument('--paquete',type=Path,required=True)
    comprobar(p.parse_args().paquete/'pruebas')
