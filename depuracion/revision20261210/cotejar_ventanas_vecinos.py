"""Coteja el transporte simultáneo de descenso y citas en prefijos finitos."""
import argparse
from collections import Counter
from fractions import Fraction


def clasico_prefijo(m, pasos):
    x = m
    peso = 0
    camino = [(x, peso)]
    for _ in range(pasos):
        if x % 2:
            peso += 1
            x = 3*x+1
        x //= 2
        camino.append((x,peso))
    return camino


def afin_desde_semilla(m, pasos):
    b = 0
    potencia = 1
    impar = 0
    sitios = []
    for j in range(pasos+1):
        x, resto = divmod(potencia*m+b,2**j)
        assert not resto
        sitios.append((x,impar))
        if x % 2:
            b = 3*b+2**j
            potencia *= 3
            impar += 1
    return sitios


def probar(b, h, cantidad, radio):
    j = 3*b+h
    modulo = 2**h
    # Reloj de cada visitante hasta j+3. Se escoge el comienzo sobre la
    # frontera de desigualdad para que ninguna cita corta pueda ser transversal.
    u0 = (radio+3)*3**(j+3) + 7
    observada = Counter()
    modelo = {}
    for u in range(u0,u0+cantidad):
        m = 8**b*u-5
        prefijo = clasico_prefijo(m,j)
        corte = next((k for k,(x,_) in enumerate(prefijo) if x < m),j+1)
        teorico = next((k for k,(_,s) in enumerate(prefijo) if 3**s < 2**k),j+1)
        assert corte == teorico
        visitas = []
        for d in range(1,radio+1):
            vecino = clasico_prefijo(m-d,j+3)
            llegadas = {x for x,_ in vecino}
            fisica = next((k for k,(x,_) in enumerate(prefijo[:corte]) if x in llegadas),j+1)
            directa = afin_desde_semilla(m-d,j)
            equilibrada = next((k for k,(x,s) in enumerate(prefijo[:corte]) if directa[k] == (x,s)),j+1)
            assert fisica == equilibrada
            visitas.append(fisica)
        registro = (corte,tuple(visitas))
        r = u % modulo
        assert modelo.setdefault(r,registro) == registro
        observada[registro] += 1
    assert len(modelo) == modulo
    uniforme = Counter(modelo.values())
    distancia = sum(abs(Fraction(n,cantidad)-Fraction(uniforme[k],modulo)) for k,n in observada.items())/2
    assert distancia <= Fraction(modulo,cantidad)
    print(f"b={b}, H={h}, {cantidad} semillas, {radio} vecinos, {len(uniforme)} registros; distancia={distancia}.")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bloques', type=int, nargs='+', required=True)
    p.add_argument('--horizontes', type=int, nargs='+', required=True)
    p.add_argument('--radio', type=int, required=True)
    args = p.parse_args()
    if min(args.bloques)<3 or min(args.horizontes)<0 or args.radio<1:
        p.error('Se requieren b≥3, H≥0 y radio positivo.')
    assert 3**96 < 2**155
    assert 2*3**9*981**600 < 1000**600
    assert 32**20 > 27**20*3**3
    assert 9*20000 > 160000
    print('Cuatro márgenes racionales verificados.')
    for b in args.bloques:
        for h in args.horizontes:
            probar(b,h,3*2**h+5,args.radio)
