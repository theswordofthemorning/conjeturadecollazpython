"""Certifica el primer visitante absoluto en rampas con cierre por mitades."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def programa_en_racional(x, pasos):
    sitios = [(x,0)]
    peso = 0
    for _ in range(pasos):
        bit = x.numerator % 2
        peso += bit
        x = (3**bit*x+bit)/2
        assert x.denominator%2 == 1
        sitios.append((x,peso))
    return sitios


def tiene_aditivo(b, r, h, potencias):
    """Resta cada monomio usando su valuación; recupera la palabra si existe."""
    anterior = -1
    for restantes in range(r-1,-1,-1):
        if b <= 0:
            return False
        posicion = (b&-b).bit_length()-1
        if not anterior < posicion < h:
            return False
        b -= potencias[restantes] << posicion
        anterior = posicion
    return b==0


def testigos_cortos(a, s, j, potencias):
    """Dos árboles: pasos binarios con numerador y tramos impares con fracciones."""
    pendientes = [(1,0,0)]
    nodos = 0
    while pendientes:
        n,h,r = pendientes.pop()
        nodos += 1
        assert potencias[r] << j <= potencias[s] << h
        libres = min(a-h,s-r)
        if libres and potencias[r+libres] << j >= potencias[s] << (h+libres):
            pendientes.append((n,h+1,r))
            candidato = n+(1 << (a-h-1))
            if candidato%3 == 0:
                pendientes.append((candidato//3,h+1,r+1))
    p = Fraction(potencias[s],2**j)
    tramos = [(Fraction(-1,2**a),Fraction(1),0,0)]
    comprimidos = 0
    while tramos:
        z,g,h,r = tramos.pop()
        comprimidos += 1
        assert g <= p
        if r==s:
            continue
        par = z
        for e in range(1,a-h+1):
            nuevo = 3*g/2**e
            if nuevo*Fraction(3,2)**min(a-h-e,s-r-1) < p:
                break
            hijo = (2*par-1)/3
            if hijo.denominator%3 != 0:
                tramos.append((hijo,nuevo,h+e,r+1))
            par *= 2
    return nodos,comprimidos


@lru_cache(maxsize=None)
def masa(resto, digitos):
    if digitos == 0:
        return Fraction(1)
    if resto%3 == 0:
        return Fraction(0)
    modulo = 3**(digitos-1)
    periodo = 2*modulo
    total = Fraction(0)
    for e in range(1,periodo+1):
        numerador = (resto << e)-1
        if numerador%3 == 0:
            total += Fraction(9,4**e)*masa((numerador//3)%modulo,digitos-1)
    return total/(1-Fraction(1,4**periodo))


@lru_cache(maxsize=None)
def cruza_antes(resto, digitos, umbral):
    # El último impar se incluye en la masa cuadrática.
    if digitos <= 1:
        return False
    modulo = 3**(digitos-1)
    e = 1
    while Fraction(3,2**e)*Fraction(3,2)**(digitos-2) > umbral:
        numerador = (resto << e)-1
        if numerador%3 == 0:
            ganancia = Fraction(3,2**e)
            if ganancia > umbral or cruza_antes((numerador//3)%modulo,
                                                 digitos-1,umbral/ganancia):
                return True
        e += 1
    return False


def crear_cotejo_cola(a, potencias):
    modulo = 2**a
    inversas = [pow(q,-1,modulo) for q in potencias]

    @lru_cache(maxsize=30000)
    def cola(z, quedan):
        if not 0<=quedan<=a:
            return False
        x = (z+inversas[quedan])%modulo
        aditivo = impares = 0
        for k in range(a):
            bit=x%2
            aditivo=3**bit*aditivo+bit*2**k
            impares+=bit
            x=paso(x)
        return quedan==impares and potencias[quedan]*z+aditivo==-1
    return cola


def cotejar(t, cita, banda, sitio, digitos):
    s = t+1
    j = sitio if sitio is not None else cita-1
    a = j-t
    descenso = (3**s).bit_length()
    if not 2 <= a < j or not cita < descenso or j >= descenso:
        raise ValueError('La fecha debe seguir a la rampa y preceder al descenso.')
    potencias = [3**r for r in range(s+1)]
    p = Fraction(potencias[s],2**j)
    u0 = Fraction(1,3**s)
    m0 = 2**t*u0-1
    rutas = [programa_en_racional(m0-i,descenso) for i in range(5)]
    assert rutas[0][t+2] == (0,s)
    assert next(h for h in range(descenso) if rutas[4][h]==rutas[0][h]) == cita
    assert not any(rutas[i][h]==rutas[0][h] for i in (1,2,3) for h in range(descenso))
    nodos,comprimidos = testigos_cortos(a,s,j,potencias)
    cola = crear_cotejo_cola(a,potencias)
    empates = []
    candidatos = 0
    for v in range(1,s//3+2):
        z,peso = -v,0
        for h in range(a,j+1):
            for r in range(s+1):
                if potencias[r] << j < potencias[s] << h:
                    continue
                candidatos += 1
                b = potencias[r]*v-(1 << (h-a))
                directa = tiene_aditivo(b,r,h,potencias)
                assert directa == cola(z,r-peso)
                if directa:
                    empates.append((v,h,r))
            peso += z%2
            z=paso(z)
    esperados = [(1,j,s),(5,j,s)] if j >= cita else [(1,j,s)]
    assert empates == esperados, empates

    conteos = Counter()
    modulo_ternario = 3**digitos
    sumas = [Fraction(0) for _ in range(modulo_ternario)]
    precoces = set()
    for b in range(1,digitos+1):
        for x in range(3**b):
            hijo_par = masa((2*x)%3**b,b)
            hijo_impar = masa(((2*x-1)//3)%3**(b-1),b-1) if x%3 == 2 else 0
            assert 4*masa(x,b) == hijo_par+9*hijo_impar
    for l in range(banda):
        h = j+l
        limite = int((Fraction(2**t,potencias[s])+Fraction(s,3))*(1<<l))
        for v in range(1,limite+1,2):
            z,peso = -v,0
            for _ in range(h-a):
                peso += z%2
                z=paso(z)
            b = potencias[s]*v-(1 << (h-a))
            directa = tiene_aditivo(b,s,h,potencias)
            assert directa == cola(z,s-peso)
            if not directa:
                continue
            conteos[l]+=1
            for u in range(modulo_ternario):
                resto = (-v+pow(2,h-a,modulo_ternario)*u)%modulo_ternario
                if cruza_antes(resto,digitos,2**l):
                    precoces.add(u)
                sumas[u] += masa(resto,digitos)/4**l
    assert Fraction(3,2)**(digitos-1) <= 2**banda
    peor = max(masa(x,digitos) for x in range(modulo_ternario))
    error = peor*Fraction(s+3,3)*Fraction(2,2**banda)
    u = min(set(range(modulo_ternario))-precoces,key=sumas.__getitem__)
    garantizada = 1-sumas[u]-error
    assert garantizada>0
    print(f't={t}, J={cita}, D={descenso}, sector={(3**(t-2)*pow(3**s,-1,8))%8}, '
          f'u≡{u} (mod {modulo_ternario}), sitio auditado {j}, P={p}.')
    print(f'Árbol corto: {nodos} nodos binarios, {comprimidos} nodos por tramos. '
          f'{candidatos} candidatos enteros con ganancia ≥P, empates {[-v for v,h,r in empates]}.')
    print(f'Prefijos por exceso de longitud 0..{banda-1}: {[conteos[i] for i in range(banda)]}.')
    print(f'Masa enumerada {sumas[u]}, máximo por clase {peor}. Cola ≤{error}; fracción garantizada ≥{garantizada}, '
          f'al menos {int(garantizada*10**6)} por millón.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--casos', nargs='+', required=True, help='Pares longitud:primera_visita.')
    ap.add_argument('--banda', type=int, required=True)
    ap.add_argument('--en-la-cita', action='store_true', help='Exigir unicidad en el sitio de la visita.')
    ap.add_argument('--sitio', type=int, help='Último sitio que debe tener el cuarto como único menor.')
    ap.add_argument('--digitos', type=int, default=1, help='Número de dígitos ternarios fijados en u.')
    args = ap.parse_args()
    if args.banda<1 or args.digitos<1:
        ap.error('La banda y el número de dígitos deben ser positivos.')
    for caso in args.casos:
        t,j = map(int,caso.split(':'))
        cotejar(t,j,args.banda,j if args.en_la_cita else args.sitio,args.digitos)
