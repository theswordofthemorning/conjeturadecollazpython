"""Recupera las k antepasadas positivas menores, en orden, con presupuesto de impares."""
import argparse
from fractions import Fraction
from functools import lru_cache
from heapq import heappush, heappop
from cotejar_prefijos_del_maximo import resolver


def visita_con_presupuesto(n,y,s):
    x = n
    r = 0
    # Un paso impar lleva a lo sumo a 2x; uno par, a x/2.
    for h in range(n.bit_length()+2*s+1):
        if x==y:
            return h
        if x%2:
            if r==s:
                break
            r += 1
            x = (3*x+1)//2
        else:
            x //= 2
    return None


def menores_por_fraccion(y,s,k):
    if y<1 or s<0 or k<1:
        raise ValueError('Se requiere un blanco positivo, s≥0 y k≥1.')
    factor = 1<<(k-1)
    if (y+1)*(1<<s) <= (s+1)*3**s:
        pequenas = []
        for n in range(1,factor*s+1):
            h = visita_con_presupuesto(n,y,s)
            if h is not None:
                pequenas.append((n,h))
                if len(pequenas)==k:
                    return pequenas
    _,palabras = resolver(y,s,Fraction(2,3*factor))
    relojes = {}
    for h,r,b in palabras:
        n,resto = divmod((y<<h)-b,3**r)
        assert n>=1 and resto==0
        if n not in relojes or h<relojes[n]:
            relojes[n] = h
    assert len(relojes)>=k
    return sorted(relojes.items())[:k]


@lru_cache(maxsize=8192)
def ganancia_maxima(residuo, presupuesto):
    ganancia, _ = resolver(residuo, presupuesto, Fraction(1))
    return ganancia


def intervalo_de_la_minima(y, s):
    if not s or y%3 == 0:
        return y, y
    ganancia = ganancia_maxima(y%3**s, s)
    centro = Fraction(y, 1)/ganancia
    inferior = centro-Fraction(s, 3)
    return max(1, -(-inferior.numerator//inferior.denominator)), int(centro)


def minima_por_intervalo(y, s):
    inferior, superior = intervalo_de_la_minima(y, s)
    for n in range(inferior, superior+1):
        h = visita_con_presupuesto(n, y, s)
        if h is not None:
            return n, h
    raise AssertionError('El intervalo debe contener una antepasada.')


def menores(y, s, k):
    """Lista numérica exacta con el primer reloj de cada origen positivo."""
    if y < 1 or s < 0 or k < 1:
        raise ValueError('Se requiere y≥1, s≥0 y k≥1.')
    if s == 0 or y%3 == 0:
        return [(y<<i, i) for i in range(k)]
    if k == 1:
        return [minima_por_intervalo(y, s)]

    # Una entrada de origen se emite; una de árbol se abre por su cota inferior.
    origen, arbol = 0, 1
    cola = [(1, arbol, y, s, 0)]
    lista = []
    while len(lista) < k:
        _, tipo, z, restantes, h = heappop(cola)
        if tipo == origen:
            lista.append((z,h))
            continue

        heappush(cola, (z, origen, z, restantes, h))
        hijos = [(2*z, restantes)]
        if restantes and z%3 == 2:
            hijos.append(((2*z-1)//3, restantes-1))
        for padre, presupuesto in hijos:
            if padre != y:
                cota, _ = intervalo_de_la_minima(padre, presupuesto)
                heappush(cola, (cota, arbol, padre, presupuesto, h+1))
    return lista


def cotejar_pequenos(hasta,grados,k):
    for s in grados:
        for y in range(1,hasta+1):
            esperadas = []
            for n in range(1,(y<<(k-1))+1):
                h = visita_con_presupuesto(n,y,s)
                if h is not None:
                    esperadas.append((n,h))
                    if len(esperadas)==k:
                        break
            assert menores(y,s,k)==esperadas
            assert minima_por_intervalo(y,s)==esperadas[0]
            if k <= 6:
                assert menores_por_fraccion(y,s,k)==esperadas
        print(f's={s}, k={k}: {hasta} listas y sus relojes coinciden con la búsqueda directa.')


def contrastar_octava(x,k):
    # Censo sin presupuesto: estos caminos concretos se siguen hasta el ciclo de uno.
    respuestas = [[] for _ in range(x)]
    for n in range(1,((2*x-1)<<(k-1))+1):
        z,h = n,0
        while z!=1:
            if x<=z<2*x and len(respuestas[z-x])<k:
                respuestas[z-x].append((n,h))
            z = (3*z+1)//2 if z%2 else z//2
            h += 1
    aciertos = [0]*k
    primera_falla = None
    for y,referencia in enumerate(respuestas,x):
        assert len(referencia)==k
        s = y.bit_length()
        obtenidas = menores(y,s,k)
        for i in range(k):
            aciertos[i] += obtenidas[:i+1]==referencia[:i+1]
            assert obtenidas[i][0]>=referencia[i][0]
        if obtenidas!=referencia and primera_falla is None:
            primera_falla = (y,referencia,obtenidas)
    print(f'[{x},{2*x}), presupuesto igual al número de bits, aciertos por longitud: {aciertos}.')
    print(f'Primer desacuerdo completo: {primera_falla}.')


def cotejar_rangos_largos():
    for y, s, k in [(1,7,120), (2,9,128), (13,12,100), (27,8,256), (41,4,128)]:
        lista = menores(y,s,k)
        tope = lista[-1][0]
        encontrados = []
        pila = [(y,0,s)]
        while pila:
            z, h, r = pila.pop()
            # Ningún comienzo ≤tope llega aquí con r impares si falla esta cota.
            if ((z+1)<<r) > 3**r*(tope+1):
                continue
            if z <= tope:
                encontrados.append((z,h))
            if 2*z != y:
                pila.append((2*z,h+1,r))
            if r and z%3 == 2 and (2*z-1)//3 != y:
                pila.append(((2*z-1)//3,h+1,r-1))
        assert lista == sorted(encontrados)
        if y%3 == 0:
            assert lista == [(y<<i,i) for i in range(k)]
        print(f'y={y}, s={s}, k={k}: árbol inverso exhaustivo hasta el origen de rango {k}.')


def coste_de_las_rampas():
    for t, techo in [(2048,15646062), (4096,31284488)]:
        s = t+1
        q = 1
        minimo, indice = Fraction(1), 0
        for d in range(1,s+1):
            q *= 3
            dos = 1<<(q.bit_length()-1)
            brecha = Fraction(q-dos,dos)
            if brecha < minimo:
                minimo, indice = brecha, d
        corte = s*(1+minimo)/(3*minimo)
        assert indice == 665 and int(corte)+1 == techo and techo < (1<<t)-1
        print(f't={t}, s={s}: separación mínima en d={indice}, basta m≥{techo}.')


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--blanco',type=int)
    ap.add_argument('--impares',type=int)
    ap.add_argument('--cantidad',type=int,required=True)
    ap.add_argument('--hasta',type=int)
    ap.add_argument('--grados',type=int,nargs='+')
    ap.add_argument('--octavas',type=int,nargs='+')
    ap.add_argument('--rangos-largos',action='store_true')
    ap.add_argument('--coste-rampas',action='store_true')
    args = ap.parse_args()
    if args.cantidad<1:
        ap.error('La cantidad debe ser positiva.')
    if args.rangos_largos:
        cotejar_rangos_largos()
    if args.coste_rampas:
        coste_de_las_rampas()
    if args.hasta is not None:
        if args.hasta<1 or not args.grados or min(args.grados)<0:
            ap.error('El cotejo requiere un tope positivo y grados no negativos.')
        cotejar_pequenos(args.hasta,args.grados,args.cantidad)
    if args.octavas:
        if min(args.octavas)<3:
            ap.error('Las octavas del censo deben empezar por encima del ciclo de uno.')
        for x in args.octavas:
            contrastar_octava(x,args.cantidad)
    if args.blanco is not None:
        s = args.impares if args.impares is not None else args.blanco.bit_length()
        print(f'Blanco {args.blanco}, s={s}: {menores(args.blanco,s,args.cantidad)}.')
