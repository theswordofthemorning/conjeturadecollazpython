"""Prueba de cobertura ternaria finita y mayoración de todos los primeros cruces restantes."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb

from criba_predecesoras import construir


def candidatos_inversos(b):
    """Primer cruce de pendiente, leyendo desde la imagen hacia el antepasado."""
    mod = 3**b
    potencias = [3**s for s in range(b+1)]
    largo = mod.bit_length()-1
    inversas = [pow(2,-j,mod) for j in range(largo+1)]
    clases = [set() for _ in range(b+1)]
    pila = [(0,0,0)]
    while pila:
        j,s,r = pila.pop()
        if potencias[s] > 2**j:
            clases[s].add(r % potencias[s])
            continue
        # Incluso dando inmediatamente todos los impares disponibles.
        if 2**(j+b-s) >= mod:
            continue
        pila.append((j+1,s,r))
        if s < b:
            pila.append((j+1,s+1,(r+potencias[s]*inversas[j+1])%mod))
    return clases


def candidatos_directos(b):
    """Recorre en sentido físico palabras cuyo multiplicador final es el menor prefijo no vacío."""
    clases = [set() for _ in range(b+1)]
    for n in range(1,b+1):
        potencia = 3**n
        fin = potencia.bit_length()-1
        inversa = pow(2,-fin,potencia)
        pila = [(0,0,0)]
        while pila:
            j,s,aditivo = pila.pop()
            if j == fin:
                if s == n:
                    clases[n].add(aditivo*inversa%potencia)
                continue
            if (j and 3**s * 2**fin <= potencia*2**j) or n-s > fin-j:
                continue
            pila.append((j+1,s,aditivo))
            if s<n:
                pila.append((j+1,s+1,3*aditivo+2**j))
    return clases


def cobertura(clases,b):
    """Masa disjunta ya certificada, separada por la clase de la imagen módulo nueve."""
    minimas = [set() for _ in clases]
    masas = [Fraction() for _ in range(9)]
    for s in range(1,b+1):
        for r in clases[s]:
            if any(r % 3**i in minimas[i] for i in range(1,s)):
                continue
            minimas[s].add(r)
            if s==1:
                for a in range(r,9,3):
                    masas[a] += Fraction(1,9)
            else:
                masas[r%9] += Fraction(1,3**s)
    return masas


def primeras_expansiones(b, corte):
    """Multiplicidades por grado y resto módulo nueve, aun cuando dos cilindros se solapan."""
    vivo = {(0,0):1}
    masa = [Fraction() for _ in range(9)]
    for j in range(1,(3**corte).bit_length()):
        nuevos = Counter()
        inv = pow(2,-j,9)
        for (s,r),v in vivo.items():
            nuevos[s,r] += v
            if s == corte:
                continue
            rr = (r + (3**s % 9)*inv)%9
            if 3**(s+1)>2**j:
                if s+1>b:
                    masa[rr] += Fraction(v,3**(s+1))
            else:
                nuevos[s+1,rr] += v
        vivo = nuevos
    return masa


def primeros_por_resta(b, corte):
    """Descuenta de todas las palabras las que ya cruzaron en una longitud menor."""
    anteriores = []
    masa = [Fraction() for _ in range(9)]
    for s in range(2,corte+1):
        j = (3**s).bit_length()-1
        if 2**(j-1) < 3**(s-1):
            continue
        cuentas = [0]*9
        # La palabra que empieza en impar ya cruzó al primer paso. Entre las
        # otras, el primer y segundo impar fijan el resto terminal módulo 9.
        for segundo in range(3,j-s+3):
            multiplicidad = comb(j-segundo,s-2)
            for primero in range(2,segundo):
                r = (pow(2,-primero,9)+3*pow(2,-segundo,9))%9
                cuentas[r] += multiplicidad
        for largo, impares, previas in anteriores:
            if 0 <= s-impares <= j-largo:
                extensiones = comb(j-largo,s-impares)
                for r in range(9):
                    cuentas[r] -= previas[r]*extensiones
        assert min(cuentas)>=0 and j*sum(cuentas)<=comb(j,s)
        anteriores.append((j,s,cuentas))
        if s>b:
            for r in range(9):
                masa[r] += Fraction(cuentas[r],3**s)
    return masa


def cola_rotaciones(inicio, fin):
    """A lo sumo una rotación cruza por primera vez en su último paso."""
    suma = Fraction()
    for s in range(inicio+1,fin+1):
        p = 3**s
        j = p.bit_length()-1
        if 2**(j-1) >= p//3:
            suma += Fraction(comb(j,s),j*p)
    q = Fraction(97,100)
    assert Fraction(8,3)**8 < (5*q)**5 and 3**5<2**8
    return suma + q**(fin+1)/((fin+1)*(1-q))


def verificar(b, corte, fin):
    clases = candidatos_inversos(b)
    assert clases == candidatos_directos(b)
    masas = cobertura(clases,b)
    anteriores = cobertura(clases,9)
    _, testigos, posibles = construir(9)
    assert set(testigos)==posibles
    assert [v*3**9 for v in anteriores] == [sum(r%9==a for r in testigos) for a in range(9)]
    cola = primeras_expansiones(b,corte)
    assert cola == primeros_por_resta(b,corte)
    resto = cola_rotaciones(corte,fin)
    # Sólo los restos 1 y 7 admiten cilindros adicionales: 2,4,5,8 ya están llenos.
    assert [a for a in range(9) if masas[a]==Fraction(1,9)] == [2,4,5,8]
    print("profundidad",b,"clases cubiertas por resto mod 9",*[int(v*3**b) for v in masas])
    print("cola global no asignada <", (resto*10**10).__ceil__(),"/10^10")
    def intervalo(piso, techo):
        return (piso*10**6).__floor__(), (techo*10**6).__ceil__()
    for a in (1,7):
        sup=1-9*masas[a]
        print("fracción superviviente dentro de",a,"mod 9, por millón:",
              *intervalo(sup-9*(cola[a]+resto),sup))
    sup=1-sum(masas)
    print("fracción superviviente total, por millón:",
          *intervalo(sup-cola[1]-cola[7]-resto,sup))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--impares",required=True,type=int)
    p.add_argument("--corte",required=True,type=int)
    p.add_argument("--fin",required=True,type=int)
    args=p.parse_args()
    if not 9<=args.impares<args.corte<args.fin:
        p.error("Se requiere 9 ≤ impares < corte < fin.")
    verificar(args.impares,args.corte,args.fin)
