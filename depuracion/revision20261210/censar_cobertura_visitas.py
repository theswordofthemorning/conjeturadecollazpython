"""Cobertura por descenso, presupuesto impar del visitante y encuentros equilibrados."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'revision20261209'))
from censar_encuentros_menores import barrera, contar, mejores_palabras, menor_fisico
from cotejar_prefijos_del_maximo import resolver, tabla_bloques
from cotejar_frontera_cobertura import cotejar as cotejar_frontera
from bordes_encuentros_menores import cotejar as cotejar_bordes


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def maximos_de_peso(k, pot):
    # En los supervivientes sólo hacen falta los pesos con ganancia final >1.
    minimo = next(r for r in range(k+1) if pot[r]>1<<k)
    maximos = {}
    pila = [(0,0,0)]
    while pila:
        h,r,b = pila.pop()
        if h==k:
            clave = r,b%pot[r]
            maximos[clave] = max(b,maximos.get(clave,-1))
            continue
        if r+k-h>minimo:
            pila.append((h+1,r,b))
        pila.append((h+1,r+1,3*b+(1<<h)))
    return maximos


def instantanea(k,b,modulo,mejores):
    pot = [3**r for r in range(k+b+1)]
    bal = maximos_de_peso(k,pot)
    inversas = [pow(2,-j,modulo) for j in range(k+1)]
    todo = (1<<modulo)-1
    multiplos = sum(1<<u for u in range(0,modulo,3))

    @lru_cache(maxsize=None)
    def vivos(j,r,resto,aditivo):
        mascara = 0
        for u in range(modulo):
            y = (pot[r]*u+resto)*inversas[j]%modulo
            w,h,c = mejores[y]
            iz,der = pot[r]<<h,pot[w]<<j
            if iz>der or (iz==der and aditivo>=c):
                mascara |= 1<<u
        return mascara

    pendiente = [(0,0,0,todo)]
    brutos = cob_b = cob_eq = juntos = juntos3 = 0
    frontera = Counter()
    while pendiente:
        j,r,B,mascara = pendiente.pop()
        if pot[r] < 1<<j:
            continue
        # Si hay empate de pendientes, necesariamente r≤b.
        mascara &= vivos(j,r,B%modulo,B if r<=b else 0)
        if j==k:
            brutos += 1
            cob_b += mascara.bit_count()
            if B!=bal[r,B%pot[r]]:
                continue
            cob_eq += 1
            juntos += mascara.bit_count()
            juntos3 += (mascara&multiplos).bit_count()
            if mascara:
                # Tras k≥2b, la barrera garantiza r≥b y la imagen ya no depende de u.
                assert r>=b and (1<<j)>pot[b]
                y = B*inversas[j]%modulo
                frontera[r,y] += mascara.bit_count()
            continue
        pendiente.extend([(j+1,r,B,mascara),(j+1,r+1,3*B+(1<<j),mascara)])
    assert brutos==barrera(k)[k]
    return brutos,cob_b,cob_eq,juntos,juntos3,frontera


def extender(k,plazo,b,modulo,mejores,estados):
    resultados = {k:sum(estados.values())}
    inv = pow(2,-1,modulo)
    pot = [3**r for r in range(plazo+1)]
    for j in range(k+1,plazo+1):
        sig = Counter()
        for (r,y),n in estados.items():
            for bit in [0,1]:
                w = r+bit
                z = ((3*y+1 if bit else y)*inv)%modulo
                h,i,_ = mejores[z]
                if pot[w]>1<<j and pot[w]<<i > pot[h]<<j:
                    sig[w,z] += n
        estados = sig
        resultados[j] = sum(sig.values())
    return resultados


def cotejo_literal(k, b):
    """Recorre un período físico, con árboles inversos sin comparar pendientes."""
    modulo = 3**b
    mejores, _ = mejores_palabras(b)
    directos = [0]*5
    for m in range(2, 2+(modulo<<k)):
        y, peso = m, 0
        visitado = menor_fisico(y, m, b, modulo.bit_length())
        for _ in range(k):
            peso += y%2
            y = paso(y)
            if y < m:
                break
            visitado |= menor_fisico(y, m, b, modulo.bit_length())
        else:
            pila = [(y, k, peso)]
            equilibrado = False
            while pila and not equilibrado:
                z, quedan, impares = pila.pop()
                if quedan == 0:
                    equilibrado = z < m
                    continue
                if quedan > impares:
                    pila.append((2*z, quedan-1, impares))
                if impares and z%3 == 2:
                    pila.append(((2*z-1)//3, quedan-1, impares-1))
            directos[0] += 1
            directos[1] += not visitado
            directos[2] += not equilibrado
            directos[3] += not (equilibrado or visitado)
            directos[4] += m%3 == 0 and not (equilibrado or visitado)
    t, p, e, n, n3, _ = instantanea(k, b, modulo, mejores)
    assert directos == [modulo*t, p, modulo*e, n, n3]
    print(f'Cotejo literal k={k}, presupuesto={b}, período={modulo<<k}: {directos}.')


def recorrer(x, h):
    peso = 0
    for _ in range(h):
        peso += x%2
        x = paso(x)
    return x, peso


def tramo_antes_del_descenso(m):
    z = m
    sitios = set()
    while z >= m and z not in sitios:
        sitios.add(z)
        z = paso(z)
    assert z < m
    return sitios


def orbita_hasta_repeticion(z):
    sitios = set()
    while z not in sitios:
        sitios.add(z)
        z = paso(z)
    return sitios


def cotejar_familias():
    for x, h, sector in [(184, 8, 3), (236, 9, 7)]:
        y, r = recorrer(x, h)
        z, s = recorrer(3*x+2, h)
        assert y == z and r == s+1 and (3*(x+1))%8 == sector
        print(f'Sector {sector}: x={x} módulo {1<<h}, sitio={y}, pesos={r},{s}.')
    # Dos bloques de diez pasos dan la función afín de cada clase de veinte bits.
    bloques = tabla_bloques(10)
    potencias = [3**r for r in range(11)]

    def veinte(z):
        peso = 0
        for _ in range(2):
            r, b = bloques[z%1024]
            z = (potencias[r]*z+b)//1024
            peso += r
        return z, peso

    por_sector = [0,0]
    for x in range(0,1<<20,4):
        y, r = veinte(x)
        z, s = veinte(3*x+2)
        if y == z and r == s+1:
            por_sector[(x%8)//4] += 1
    assert por_sector == [16490,13687] and 3**35 > 1<<55
    print(f'Veinte pasos adicionales: {por_sector} clases de 131072 en los sectores 3,7.')
    for m, a, j, h in [(81,27,1,55), (111,27,1,26), (2247,1819,1,53),
                        (205,169,0,14), (91,55,0,12)]:
        y, s = recorrer(m, j)
        z, r = recorrer(a, h)
        assert a < m and y == z and (3**r<<j) > (3**s<<h)
        print(f'Excepción por traslado: m={m}, a={a}, j={j}, h={h}, r={r}, blanco={z}.')
    for resto, divisiones, parametros in [(5, 5, [1253,261,37]), (21, 4, [2549,117,85])]:
        for u, clase, modulo in zip(parametros, [60,4,2], [81,9,3]):
            m = (u<<900)-5
            assert pow(9,300,32)*u%32 == resto and m%modulo == clase
            if clase == 60:
                assert recorrer(64*(m//81)+47,5)[0] == 2*m+1
                assert recorrer(2*m+1,7)[0] == recorrer(m,6)[0]
            elif clase == 4:
                assert recorrer((8*m-5)//9,3)[0] == m
            else:
                assert paso((2*m-1)//3) == m
        print(f'Quinta salida, {divisiones} mitades prescritas: tres llegadas tempranas comprobadas.')
    fases = [(1,4,15,[1,2,4,6,8]), (5,9,507,[]), (17,11,2031,[])]
    fase_cinco = [(20,86,[4,5,8,9]), (40,145,[2,8,9]), (40,95,[2,4,5]),
                  (40,45,[8,9]), (20,18,[4,5]), (20,478,[2]), (12,987,[])]
    fases.extend((5,3*b,(u<<(3*b))-5,ds) for b,u,ds in fase_cinco)
    for c, t, m, previstos in fases:
        assert (m+c)%(1<<t) == 0
        tramo = tramo_antes_del_descenso(m)
        distancias = [d for d in range(1,13) if tramo & orbita_hasta_repeticion(m-d)]
        assert distancias == previstos
        print(f'Fase {c}, m={m}: entre doce vecinos llegan {distancias}.')
    for c, t, esperado in [(1,12,6), (5,12,0), (17,11,0)]:
        m = (1<<t)-c
        tramo = tramo_antes_del_descenso(m)
        cuenta = sum(bool(tramo & orbita_hasta_repeticion(m-d)) for d in range(1,1001))
        assert cuenta == esperado
        print(f'Fase {c}, m={m}: entre mil vecinos llegan {cuenta}.')
    for t in (512,4096):
        for sector, u in [(3,19), (7,7)]:
            m = (u<<t)-1
            assert m%3 == 0 and pow(3,t-2,8)*u%8 == sector
            tramo = tramo_antes_del_descenso(m)
            assert not tramo & orbita_hasta_repeticion(m-4)
            print(f't={t}, u={u}, sector={sector}, D={len(tramo)}: el cuarto nunca visita antes de D.')


def cotejar_obstruccion(t):
    s = t+1
    potencia = 3**s
    j = potencia.bit_length()-1
    a = j-t
    raiz = -pow(2,-a,potencia)%potencia
    ganancia, palabras = resolver(raiz,s,Fraction(1))
    assert ganancia == Fraction(potencia,1<<j)
    assert palabras == {(j,s,potencia-(1<<t))}
    # Un representante con la misma palabra, por encima del borde de descenso.
    periodo = 1<<(j+1-t)
    u = periodo+pow(potencia,-1,periodo)
    m = (u<<t)-1
    x = m
    for _ in range(j):
        x = paso(x)
        assert x >= m
    assert x%2 == 0 and x//2 < m and x == (potencia*u-1)>>a
    print(f't={t}, D={j+1}, peso={s}, única palabra de máximo hasta grado {s}.')


def verificar_ejemplos(semillas):
    vistas = {}
    limite = max(semillas)
    for n in range(1,limite+1):
        z = n
        orbita = []
        recorridos = set()
        while z not in recorridos and z not in (1,2):
            recorridos.add(z)
            orbita.append(z)
            z = paso(z)
        if z in (1,2):
            orbita.extend([2,1] if z==2 else [1,2])
        if n in semillas:
            d = next(i for i,y in enumerate(orbita) if y<n)
            j = next((i for i,y in enumerate(orbita[:d]) if y in vistas),None)
            testigo = (orbita[d],0) if j is None else vistas[orbita[j]]
            print(f'm={n}, D={d}, H={d if j is None else j}, testigo (origen,reloj)={testigo}.')
        for h,y in enumerate(orbita):
            vistas.setdefault(y,(n,h))


def censo(plazos,b,tope):
    modulo=3**b
    mejores,_=mejores_palabras(b)
    plazos=sorted(set(plazos))
    base=min(tope,max(plazos))
    if min(base,min(plazos)) < 2*b:
        raise ValueError('Los plazos del censo deben ser al menos el doble del presupuesto.')
    datos={}
    for k in sorted({min(k,base) for k in plazos}):
        datos[k]=instantanea(k,b,modulo,mejores)
    fuera=extender(base,max(plazos),b,modulo,mejores,datos[base][-1])
    libres={u:1 for u,v in enumerate(mejores) if v==(0,0,0)}
    por_b=contar(b,max(plazos),libres)
    terra=barrera(max(plazos))
    print('k Terras/2^k con_presupuesto/(3^b·2^k) equilibrada/2^k unión/(3^b·2^k) resto_condicional_3')
    for k in plazos:
        if k<=base:
            t,s,e,n,n3,_=datos[k]
            assert s==por_b[k] and t==terra[k]
        else:
            t,s,e,n,n3=terra[k],por_b[k],None,fuera[k],None
        print(k,t,s,e if e is not None else '—',n,n3 if n3 is not None else '—')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--plazos',nargs='+',required=True,type=int)
    ap.add_argument('--presupuesto',type=int,required=True)
    ap.add_argument('--equilibrio-hasta',type=int,required=True,
                    help='Corte de la enumeración binaria exponencial; el presupuesto impar continúa hasta cada plazo.')
    ap.add_argument('--ejemplos',nargs='*',type=int,default=[])
    ap.add_argument('--bordes',action='store_true')
    ap.add_argument('--cotejo',action='store_true')
    ap.add_argument('--rampas-sin-equilibrio',type=int,nargs='*',choices=[2048,4096],default=[])
    args=ap.parse_args()
    if not 1<=args.presupuesto<=7 or min(args.plazos)<1 or max(args.plazos)>330:
        ap.error('El cotejo de bordes disponible cubre presupuestos 1–7 y plazos 1–330.')
    if args.equilibrio_hasta < 2*args.presupuesto or min(args.plazos)<2*args.presupuesto:
        ap.error('Los plazos y el tope de equilibrio deben alcanzar dos veces el presupuesto.')
    if any(m < 2 for m in args.ejemplos):
        ap.error('Las semillas deben ser enteros de al menos dos.')
    if args.cotejo:
        cotejo_literal(8,3)
        cotejar_familias()
    for t in args.rampas_sin_equilibrio:
        cotejar_obstruccion(t)
        cotejar_frontera(t,{2048:13,4096:14}[t])
    if args.bordes:
        assert cotejar_bordes(max(args.plazos),args.presupuesto)==({},{})
    censo(args.plazos,args.presupuesto,args.equilibrio_hasta)
    if args.ejemplos:
        verificar_ejemplos(set(args.ejemplos))
