"""Máximo inverso para un residuo ternario y un tope de salidas impares."""
import argparse
from fractions import Fraction
from cotejar_rampas_cuarto_absoluto import tiene_aditivo


def candidatos(residuo, potencias, minimo, proporcion):
    """Para cada ganancia elegible, prueba los aditivos separados por 3^r."""
    for r,q in enumerate(potencias):
        limite = (r*q*proporcion.denominator)//(3*proporcion.numerator)
        h = r
        b0 = ((residuo%q)<<h)%q
        while (q*minimo.denominator) >= (minimo.numerator<<h):
            for b in range(b0,limite+1,q):
                if tiene_aditivo(b,r,h,potencias):
                    yield h,r,b
            h += 1
            b0 = (2*b0)%q


def maximo_inverso(residuo, s, proporcion):
    if s < 0 or not 0 < proporcion <= 1:
        raise ValueError('Se requiere s≥0 y una proporción en (0,1].')
    potencias = [3**r for r in range(s+1)]
    unidad = Fraction(1)
    maximo = max(Fraction(potencias[r],1<<h)
                 for h,r,b in candidatos(residuo,potencias,unidad,unidad))
    cercanas = set(candidatos(residuo,potencias,proporcion*maximo,proporcion))
    return maximo,cercanas


def arbol_entero(residuo,s,umbral):
    """Árbol directo de preimágenes enteras con todas las palabras admisibles."""
    altas = set()
    pila = [(residuo,0,0)]
    while pila:
        z,h,r = pila.pop()
        g = Fraction(3**r,1<<h)
        if g >= umbral:
            altas.add((h,r,(residuo<<h)-3**r*z))
        if g*Fraction(3,2)**(s-r) < umbral:
            continue
        pila.append((2*z,h+1,r))
        if r<s and z%3 == 2:
            pila.append(((2*z-1)//3,h+1,r+1))
    return altas


def contrastar(s):
    for x in range(3**s):
        ref = arbol_entero(x,s,Fraction(1,2))
        maximo = max(Fraction(3**r,1<<h) for h,r,_ in ref)
        for proporcion in (Fraction(1),Fraction(1,2)):
            elegidas = {w for w in ref if Fraction(3**w[1],1<<w[0]) >= proporcion*maximo}
            assert (maximo,elegidas)==maximo_inverso(x,s,proporcion)
    print(f'{3**s} residuos cotejados contra el árbol entero para s={s}, α=1 y 1/2.')


def aplicar_rampa(proporcion):
    s,j,a = 151,240,90
    potencias = [3**r for r in range(s+1)]
    residuo = -pow(2,-a,potencias[s])%potencias[s]
    m,altas = maximo_inverso(residuo,s,proporcion)
    assert m == Fraction(27,8)
    p = Fraction(potencias[s],2**j)
    assert m*proporcion <= p
    corte = {(h,r,b) for h,r,b in altas if potencias[r]<<j >= potencias[s]<<h}
    assert len(corte)==12
    por_grado = [m*proporcion]*(s+1)
    for h,r,b in altas:
        por_grado[r] = max(por_grado[r],Fraction(potencias[r],1<<h))
    factor = (Fraction(1,2**a)+sum(por_grado[1:])/3)/p
    print(f's={s}, máximo {m}, {len(altas)} palabras con G≥{proporcion} del máximo, '
          f'{len(corte)} palabras con G≥la pendiente de descenso.')
    print(f'Suma de cotas por grado {sum(por_grado[1:])}, factor para |v|/2^ℓ ≤{factor}.')
    return factor


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--contrastar',nargs='+',type=int,help='Cotejo exhaustivo a esos grados.')
    ap.add_argument('--residuo',type=int,help='Representante entero del residuo ternario.')
    ap.add_argument('--impares',type=int,help='Número máximo de impares.')
    ap.add_argument('--proporcion',type=Fraction,default=Fraction(1))
    ap.add_argument('--rampa',action='store_true',help='Aplicar al sitio 240 de la rampa de 150.')
    args = ap.parse_args()
    if args.contrastar:
        for s in args.contrastar:
            contrastar(s)
    if args.rampa:
        aplicar_rampa(args.proporcion)
    if args.residuo is not None and args.impares is not None:
        m,ramas = maximo_inverso(args.residuo,args.impares,args.proporcion)
        print(f'Máximo {m}. Palabras (h,r,B) en la fracción solicitada: {sorted(ramas)}.')
