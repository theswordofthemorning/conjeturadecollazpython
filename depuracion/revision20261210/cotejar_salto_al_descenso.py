"""Cuenta los visitantes menores que aparecen exactamente en el descenso de la rampa 150."""
import argparse
from collections import Counter
from fractions import Fraction
from cotejar_maximo_inverso import aplicar_rampa
from cotejar_rampas_cuarto_absoluto import crear_cotejo_cola, cruza_antes, masa, paso, tiene_aditivo


def cortos(a, s, j, potencias):
    # Búsqueda por bits, inclusive antes de llegar al primer entero.
    pila = [(1,0,0,0)]
    hallados = set()
    nodos = 0
    while pila:
        z,h,r,w = pila.pop()
        nodos += 1
        if potencias[r]<<j >= potencias[s]<<h:
            hallados.add((h,r,w))
        f = min(a-h,s-r)
        if f and potencias[r+f]<<j >= potencias[s]<<(h+f):
            pila.append((z,h+1,r,2*w))
            hijo = z+(1<<(a-h-1))
            if hijo%3 == 0:
                pila.append((hijo//3,h+1,r+1,2*w+1))
    # Búsqueda por último padre impar. Incluye todas las duplicaciones terminales.
    tramos = [(1,0,0,0)]
    segunda = set()
    comprimidos = 0
    while tramos:
        z,h,r,w = tramos.pop()
        comprimidos += 1
        for d in range(a-h+1):
            if potencias[r]<<j < potencias[s]<<(h+d):
                break
            segunda.add((h+d,r,w<<d))
        if r==s:
            continue
        for e in range(1,a-h+1):
            f = min(a-h-e,s-r-1)
            if potencias[r+1+f]<<j < potencias[s]<<(h+e+f):
                break
            hijo = z+(1<<(a-h-e))
            if hijo%3 == 0:
                tramos.append((hijo//3,h+e,r+1,(w<<e)+1))
    assert segunda==hallados
    return sorted(hallados),nodos,comprimidos


def adelantar_por_bloques(x, h, tabla, potencias):
    peso = 0
    bloques,resto = divmod(h,10)
    for _ in range(bloques):
        cociente,indice = divmod(x,1024)
        sitio,w = tabla[indice]
        x = sitio+potencias[w]*cociente
        peso += w
    for _ in range(resto):
        peso += x%2
        x = paso(x)
    return x,peso


def contar(banda, proporcion):
    t,s,j = 150,151,240
    a = j-t
    potencias = [3**r for r in range(s+1)]
    p = Fraction(potencias[s],2**j)
    altos,nodos,comprimidos = cortos(a,s,j,potencias)
    palabras = [format(w,'0'+str(h)+'b') if h else 'ε' for h,r,w in altos]
    assert set(palabras)=={'ε','1','11','111','1110','11100','110','11001','1100101','10'}
    maximo = max(Fraction(potencias[r],2**h) for h,r,_ in altos)
    assert maximo == Fraction(27,8)
    factor = (Fraction(1,2**a)+s*maximo/3)/p
    limite = int(factor)
    cola = crear_cotejo_cola(a,potencias)
    candidatas = empates = 0
    for v in range(1,limite+1):
        z,peso = -v,0
        for h in range(a,j+1):
            for r in range(s+1):
                if potencias[r]<<j < potencias[s]<<h:
                    continue
                candidatas += 1
                b = potencias[r]*v-(1<<(h-a))
                directa = tiene_aditivo(b,r,h,potencias)
                assert directa == cola(z,r-peso)
                if directa:
                    assert (v,h,r) in [(1,j,s),(5,j,s)]
                    empates += 1
            peso += z%2
            z = paso(z)
    assert empates == 2

    tabla = []
    for x in range(1024):
        peso = 0
        for _ in range(10):
            peso += x%2
            x = paso(x)
        tabla.append((x,peso))
    factor_refinado = aplicar_rampa(proporcion)
    assert factor_refinado <= factor
    conteos = Counter()
    masa_corta = Fraction(0)
    for l in range(banda):
        h = j+l
        for v in range(1,int(factor_refinado*(1<<l))+1,2):
            z,peso = adelantar_por_bloques(-v,h-a,tabla,potencias)
            b = potencias[s]*v-(1<<(h-a))
            directa = tiene_aditivo(b,s,h,potencias)
            assert directa == cola(z,s-peso)
            if directa:
                conteos[l] += 1
                x = (-v+8*(1<<(h-a)))%9
                assert not cruza_antes(x,2,2**l)
                masa_corta += masa(x,2)/4**l
    # A lo sumo (factor*2^l+1)/2 enteros impares v por largo.
    mayor = max(masa(x,2) for x in range(9))
    resto = mayor*(factor_refinado/2**banda+Fraction(2,3*4**banda))
    bien = 1-masa_corta-resto
    assert bien>0
    print(f't={t}, sitio {j}, pendiente {p}, máximo hasta {s} impares {maximo}.')
    print(f'Palabras cortas: {palabras}. Nodos binarios {nodos}, nodos comprimidos {comprimidos}.')
    print(f'{candidatas} ternas con v≤{limite}, únicos empates v=1 y v=5.')
    print(f'Prefijos de grado {s} por exceso 0..{banda-1}: {[conteos[i] for i in range(banda)]}.')
    print(f'Masa de frontera {masa_corta}, cola ≤{resto}.')
    print(f'Fracción con exactamente once visitantes en el descenso ≥{bien}, '
          f'al menos {int(bien*10**6)} por millón.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--banda',required=True,type=int)
    ap.add_argument('--proporcion',required=True,type=Fraction,help='Fracción del máximo para acotar los grados.')
    args = ap.parse_args()
    if args.banda<1:
        ap.error('La banda debe ser positiva.')
    contar(args.banda,args.proporcion)
