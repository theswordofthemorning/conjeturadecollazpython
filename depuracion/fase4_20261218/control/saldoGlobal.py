"""Cota de masa de bandas libres a toda precisión para cinco padres."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from contrastarCentros import C, DELTA, M, PRIORIDAD, cargar

J = 389
W = 248
BITS = 2**373
COLUMNAS = 3**14
POT = [3**i for i in range(J+2)]
PISO = [next(w for w,p in enumerate(POT) if p>1<<j) for j in range(J+1)]
PADRES = (1,4,5,7,8)


def sufijos():
    # Recuento descendente por fecha efectiva. Dos contadores, uno
    # para peso exactamente W y el otro para peso estrictamente mayor.
    actual = {(w,z,a): (int(w==W),int(w>W))
              for w in range(PISO[J],J+1) for z in (1,2) for a in (False,True)}
    salida = {}
    for j in range(J,18,-1):
        m = j-1
        r = PISO[m]-1
        if 2*(1<<m)<=3*POT[r]:
            assert r>=11 and r+1>=PISO[j]
            salida[r] = (m,*actual[r+1,2,False])
        previo = {}
        for w in range(PISO[m],m+1):
            for z in (1,2):
                for a in (False,True):
                    aviso = a or w==PISO[m]
                    pendiente = z==2 and aviso
                    n,u = actual[w+1,2,pendiente]
                    if w>=PISO[j] and (z==2 or not aviso):
                        t,v = actual[w,3-z,pendiente]
                        n += t
                        u += v
                    previo[w,z,a] = n,u
        actual = previo
    assert len(salida)==137
    return salida


def promedios(datos):
    n = [0]*(J+1)
    general = [0]*(J+1)
    especial = [0]*(J+1)
    for line in (datos/'prefijos.txt').read_text().splitlines():
        j,w,c,s = map(int,line.split())
        assert PISO[j]<=w<=j and 0<=s<=20480*c
        R = F(2**j,POT[w])
        resta = C*c-F(s,32768)
        n[j] += c
        general[j] += resta+c*R/3
        falta = max(0,F(2**J,POT[W])-R)
        especial[j] += resta*(1-falta/C)
    assert n[16]==1
    return n,especial,general


def largas(datos):
    n,especial,general = promedios(datos)
    total = F(0)
    for r,(m,x,y) in sorted(sufijos().items()):
        lam = F(POT[r],2**m)
        assert F(2,3)<=lam<1
        def mejor(tabla):
            return min((F(n[m-i],2**(m-16))+lam*tabla[m-i]/2**(m-i-16),i)
                       for i in range(min(m-16,15)+1))
        (p,a),(q,b) = mejor(especial),mejor(general)
        coste = (x*p+y*q)/2**(J-m)
        total += coste
        yield r,m,x,y,a,b,coste
    assert 0<total<F(45,10**9)


def cruce(i,horizonte):
    # Caminos leídos hacia atrás desde el primer corte en W+h+2.
    # Cada estado tiene coeficiente n / 3^(r+1). Al volver por un impar
    # se consume un trito y se conoce de nuevo el resto en el sitio.
    anterior = {(0,1,False):1,(0,2,False):1}
    pagado = F(0)
    for l in range(1,horizonte+1):
        proximo = Counter()
        reloj = 2**(4+i+l)
        for (r,z,mala),n in anterior.items():
            tres = POT[2+r]
            # Preimagen par. El bit de un nuevo resto 1 sería par.
            veto = z==2 or mala
            if not veto or reloj>=3*tres:
                proximo[r,3-z,veto] += n
            if z!=2:
                continue
            # Preimagen impar. El primer cruce da una visita nueva sólo
            # si ya se han consumido más de catorce tritos adicionales.
            if reloj<3*tres:
                if r+1>14:
                    pagado += F(n,POT[r+1])
                continue
            proximo[r+1,1,False] += n
            if not mala or reloj>=9*tres:
                proximo[r+1,2,mala] += n
        anterior = proximo
    resto = F(sum(n*POT[r+4] for (r,z,mala),n in anterior.items()),
              4**(4+i+horizonte))
    return pagado,resto,pagado+resto


def cortas(datos):
    # Franja del coste inicial y cruce de once desplazamientos por
    # las primeras dieciséis paridades después de la fecha 16.
    acc = cargar(datos,16)
    lista = leer(datos/'interseccion.csv')
    assert [(b['g'],b['D']) for b in lista]==PRIORIDAD
    inferior = {(b['g'],b['D']):(b['antes'],b['despues']) for b in lista}
    for a in PADRES:
        lineas = (datos/f'col{a}.txt').read_text().splitlines()
        p,g,d,activos = map(int,lineas[0].split())
        assert (p,g,d)==(a,0,0) and 0<activos<=COLUMNAS
        antes = despues = 0
        vistos = set()
        for line in lineas[1:]:
            p,g,d,n = map(int,line.split())
            assert a==p and d and 0<n<=activos and (g,d) not in vistos
            vistos.add((g,d))
            u = F(65536*d,POT[16+max(0,-g)])
            lo = max(0,ceil(1024*(u-DELTA))-150)
            hi = floor(1024*(u+C))
            assert d%POT[max(0,g)]==0
            z = (-1-d//POT[max(0,g)])%3
            valor = 0
            if lo<=hi:
                valor = acc(16-g,z,hi)-acc(16-g,z,min(M,lo-1))
            antes += n*valor
            t,v = inferior.get((g,d),(valor,valor))
            assert t==valor and 0<=v<=valor
            despues += n*v
        yield a,activos,F(antes,BITS*COLUMNAS),F(despues,BITS*COLUMNAS)


def resumen(datos,corte,horizonte):
    assert 1<=corte<=15 and 1<=horizonte<=300
    largos = list(largas(datos))
    escribir(datos/'largos.csv','r m exactos superiores malla1 malla2 importe',largos)
    largo = sum(t[-1] for t in largos)
    base = F(int(next(l.split()[1] for l in (datos/'base.txt').read_text().splitlines()
                      if l.startswith('neta '))),BITS)
    assert base>largo
    pasos = [(i,*cruce(i,horizonte)) for i in range(corte)]
    escribir(datos/'pasos.csv','i hasta resto coste',pasos)
    suma0,suma1 = Counter(),Counter()
    filas = leer(datos/'centros.csv')
    assert [(f['a'],f['i']) for f in filas]==[(a,i) for a in PADRES for i in range(corte)]
    for f in filas:
        i,a = f['i'],f['a']
        suma0[a] += f['ceros']*pasos[i][-1]
        suma1[a] += F(f['gasto'],BITS)*pasos[i][-1]
    lam = F(2**(4+corte),9)
    cola = 4/(3*lam*lam)+(F(144+corte,2)+C+DELTA)/lam
    for a,columnas,antes,despues in cortas(datos):
        f = F(columnas,COLUMNAS)
        anterior = f*(base-largo)-antes
        mejorado = f*(base-largo)-despues
        libre = mejorado-suma0[a]*(base-largo)-suma1[a]-cola*base
        assert f>suma0[a] and libre>F(1,10**7)
        yield (65536*a-1,columnas,base,largo,antes,despues,anterior,mejorado,
               suma0[a],suma1[a],cola,libre)


def cifras(v):
    n = floor(v*10**21)
    return f'{n//10**12}.{n%10**12:012d}'


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--datos',type=Path,required=True)
    p.add_argument('--corte',type=int,required=True)
    p.add_argument('--horizonte',type=int,required=True)
    op = p.parse_args()
    tabla = list(resumen(op.datos,op.corte,op.horizonte))
    escribir(op.datos/'saldo.csv',
              'padre columnas base largo corto cruzado anterior mejorado cero otros cola libre',tabla)
    print('Padre, columnas, piso original, piso con cruce, piso a toda precisión en ppb')
    for t in tabla:
        print(*t[:2],*[cifras(t[i]) for i in (6,7,11)])
