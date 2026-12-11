"""Audita el coste impar de las primeras antepasadas y las marcas por escala."""
import argparse
from collections import Counter
from fractions import Fraction

from cotejar_lista_antepasadas import ganancia_maxima, menores, minima_por_intervalo


def paso(n):
    return (3*n+1)//2 if n%2 else n//2


def cotejar_marcas(b):
    i = b
    limite = 1 << b
    corte = max(8, b//2)
    marcas = set(range(1, (1<<min(corte,b))+1))
    plazo = 0
    cantidades = []
    while i > corte:
        d = 1+(b-i)//8
        excepciones = 0
        for n in range(1,(1<<i)+1):
            z, p = n, 1
            for h in range(1,i+1):
                p *= 3 if z%2 else 1
                z = paso(z)
                if (p<<(d+1)) <= 1<<h:
                    assert z <= 1<<(i-d)
                    break
            else:
                excepciones += 1
                marcas.add(n)
        # Cálculo independiente por peso de las palabras que aún no cruzaron.
        pesos = {0:1}
        for h in range(1,i+1):
            pesos = {r:pesos.get(r,0)+pesos.get(r-1,0) for r in range(h+1)
                     if (3**r<<(d+1)) > 1<<h}
        assert sum(pesos.values()) == excepciones
        cantidades.append((i,d,excepciones))
        plazo += i
        i -= d

    duraciones = {n:0 for n in marcas}
    for n in range(1,limite+1):
        z, ruta = n, []
        while z not in duraciones:
            ruta.append(z)
            z = paso(z)
            assert len(ruta) <= plazo
        faltan = duraciones[z]
        for x in reversed(ruta):
            faltan += 1
            duraciones[x] = faltan
        assert duraciones[n] <= plazo
    maximo = max(duraciones[n] for n in range(1,limite+1))
    print(f'b={b}, (escala, salto, excepciones)={cantidades}, marcas={len(marcas)}, '
          f'plazo probado={plazo}, máximo físico={maximo}.')


def cotejar_octava(x, k, grados):
    listas = [[] for _ in range(x)]
    # Los k dobles del blanco empezando por él acotan todas las semillas necesarias.
    for n in range(1,((2*x-1)<<(k-1))+1):
        z, h, r = n, 0, 0
        while z != 1:
            if x <= z < 2*x and len(listas[z-x]) < k:
                listas[z-x].append((n,h,r))
            r += z%2
            z = paso(z)
            h += 1
    assert all(len(fila)==k and len({n for n,_,_ in fila})==k for fila in listas)
    histogramas = [Counter() for _ in range(k)]
    for y, fila in enumerate(listas,x):
        peso = 0
        for indice, (_, _, r) in enumerate(fila):
            peso = max(r,peso)
            histogramas[indice][peso] += 1
        # Comparar directamente ambos lados de la equivalencia en varias semillas.
        if (y-x)%max(1,x//16) == 0:
            for s in grados:
                obtenida = menores(y,s,k)
                for i in range(1,k+1):
                    exacta = [(n,h) for n,h,_ in fila[:i]]
                    assert (exacta == obtenida[:i]) == (max(r for _,_,r in fila[:i]) <= s)
    for s in grados:
        faltan = [sum(v for r,v in hist.items() if r>s) for hist in histogramas]
        print(f'[{x},{2*x}), s={s}: desacuerdos por longitud {faltan} de {x}.')
    b = (((2*x-1)<<(k-1))-1).bit_length()
    largo = b+b//8
    s0 = 0
    while 3**(8*(s0+1)) <= x**9:
        s0 += 1
    margen = 2*k+5
    fuentes = {n for fila in listas for n,h,r in fila
               if n > (largo<<k) and (h >= largo or r > s0)}
    for n in fuentes:
        z, impares = n, 0
        for h in range(1,largo+1):
            impares += z%2
            z = paso(z)
            if h in (b,largo):
                assert 3**(impares+margen) > 1<<h
    print(f'[{x},{2*x}), dos ventanas {b},{largo}, s₀={s0}: '
          f'{len(fuentes)} fuentes grandes verifican ambas desigualdades.')
    mayor = max(histogramas[-1])
    ejemplo = next(x+i for i,fila in enumerate(listas) if max(r for _,_,r in fila)==mayor)
    print(f'[{x},{2*x}), mayor presupuesto necesario para k={k}: {mayor}, ejemplo y={ejemplo}.')


def cotejar_primer_representante(r):
    q = 3**r
    g = Fraction(1)
    for d in range(1,r+1):
        p = 3**d
        dos = 1<<(p.bit_length()-1)
        g = min(g,Fraction(p-dos,dos))
    nuevos = garantizados = fisicos = 0
    for y in range(1,q):
        actual = ganancia_maxima(y,r)
        if actual == ganancia_maxima(y%(q//3),r-1):
            continue
        nuevos += 1
        suficiente = 3*y*g > r*actual*(1+g)
        garantizados += suficiente
        mejora = minima_por_intervalo(y,r)[0] < minima_por_intervalo(y,r-1)[0]
        fisicos += mejora
        assert not suficiente or mejora
    print(f'r={r}, módulo {q}: {nuevos} aumentos del máximo, {garantizados} '
          f'certificados por separación, {fisicos} reducen la mínima en el primer representante.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--escalas',type=int,nargs='+',required=True)
    ap.add_argument('--octavas',type=int,nargs='+',required=True)
    ap.add_argument('--cantidad',type=int,required=True)
    ap.add_argument('--presupuestos',type=int,nargs='+',required=True)
    ap.add_argument('--registros',type=int,nargs='+',default=[])
    args = ap.parse_args()
    if min(args.escalas)<1 or min(args.octavas)<3 or args.cantidad<1 or min(args.presupuestos)<0:
        ap.error('Se requieren escalas y cantidad positivas, octavas desde 3 y presupuestos no negativos.')
    for r in args.registros:
        if r < 1:
            ap.error('Las profundidades del censo ternario deben ser positivas.')
        cotejar_primer_representante(r)
    for b in args.escalas:
        cotejar_marcas(b)
    for x in args.octavas:
        cotejar_octava(x,args.cantidad,args.presupuestos)
