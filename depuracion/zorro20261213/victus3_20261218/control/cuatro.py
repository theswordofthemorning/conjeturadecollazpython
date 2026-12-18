"""Aislar las nuevas clases con cuatro impares adicionales y descontar las previas."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from fractions import Fraction
import json
from pathlib import Path

from contraste30 import cobertura, nucleos


M = 589824
PILOTO = 212383


def avanzar(x, h):
    w = 0
    for _ in range(h):
        w += x%2
        x = (3*x+1)//2 if x%2 else x//2
    return x,w


def desplazamiento(x, h, w, n):
    """Toda raíz de reloj h+4 y peso w+2, agrupando mitades y el impar final."""
    def invertir(y, r, j):
        if not r:
            if j==h+4:
                yield 9*y-16*n
            return
        if j+r>h+4 or not y%3:
            return
        for i in range(3-y%3,h+6-r-j,2):
            yield from invertir(((y<<i)-1)//3,r-1,j+i)
    return sorted(invertir(x,w+2,0))


def visita(n, y, r, k):
    """Agrupar las mitades de cada tramo. k es el máximo coeficiente disponible."""
    if y<n and 3**r<=k:
        return True
    if not r or not y%3:
        return False
    for i in range(3-y%3,k.bit_length()-r+1,2):
        if visita(n,((y<<i)-1)//3,r-1,k>>i):
            return True
    return False


def filtro30(a, r, t):
    n = a+M*t
    x,w = avanzar(n,30)
    m = 9<<30
    if visita(n,x,w+2,m):
        return 0
    if visita(n,x//3,w+1,m) and visita(n,3*x+x%3,w+3,m):
        return 1
    u = (r-t)*pow(2,-14,3)%3
    z = x+3**(w+2)*u
    n += m*u
    m *= 3
    assert not visita(n,z,w+3,m)
    if visita(n,z//3,w+2,m) and visita(n,3*z+z%3,w+4,m):
        return 2
    return 3


def filtro16(a, r):
    x,w = avanzar(a,16)
    def mascara(z,e):
        return list(cobertura(nucleos(0,16,z,e,14,origen=a),14))[-1]
    c = mascara(x,w+2)
    i = mascara(x//3,w+1)
    d = mascara(3*x+x%3,w+3)
    todas = (1<<3**14)-1
    vivos = todas ^ (c | (i&d))
    return vivos.bit_count(), (vivos & ((todas//511)<<r)).bit_count()


def leer(ruta):
    with ruta.open() as f:
        filas = csv.reader(f)
        next(filas)
        for fila in filas:
            yield tuple(map(int,fila))


def revisar_cortes(args, padres):
    antes = {a: (d,p,r,s) for a,_,h,_,d,p,r,s,_,_ in leer(args.tramos) if h==16}
    s = Counter()
    por_resto = defaultdict(Counter)
    nuevos = {}
    piloto = []
    for a,h,abiertas,resto,ramas,celdas,dobles,maximo in leer(args.totales):
        assert a in padres and 16<=h<=30
        assert 0<=abiertas<=1<<(h-16) and 7*abiertas<=resto<=9*abiertas
        assert 0<=dobles<=abiertas and 0<=maximo<=2
        assert ramas==celdas and (a,h) not in nuevos
        nuevos[a,h] = ramas
        if h==16:
            d,p,r,t = antes[a]
            assert p==3**(d-2) and abiertas==1 and resto==9-(1+(r!=t))*(d==4)
        if h==30:
            assert abiertas==padres[a][0]
            uno = 9*abiertas-resto-2*dobles
            por_resto[a%9].update(cero=abiertas-uno-dobles,uno=uno,dos=dobles)
        for i,x in enumerate((abiertas,resto,ramas,dobles,ramas>0)):
            s[h,i] += x
        if a==PILOTO:
            assert resto==8*abiertas and not ramas
            piloto.append(abiertas)
    assert len(nuevos)==6800*15
    for r,_,_,c,u,d in map(json.loads,args.referencia.read_text().splitlines()):
        assert por_resto[r]==Counter(cero=c,uno=u,dos=d)
    print('h sin_dos sin_cuatro altas dobles padres_con_altas')
    for h in range(16,31):
        print(h,*(s[h,i] for i in range(5)))
    print('piloto sin_dos',*piloto)
    return nuevos


def altas(args, nuevos, padres):
    repeticiones = set()
    por_b = defaultdict(Counter)
    piezas = defaultdict(set)
    tabla = defaultdict(list)
    celdas = set()
    for a,h,t,w,x,base,antes,ahora,num in leer(args.ramas):
        assert 17<=h<=30 and 0<=t<1<<(h-16)
        assert (a,h,t) not in repeticiones and antes!=ahora
        repeticiones.add((a,h,t))
        nuevos[a,h] -= 1
        n = a+M*t
        assert avanzar(n,h)==(x,w)
        lista = desplazamiento(x,h,w,n)
        assert len(lista)==num and len(set(lista))==num
        hallados = 0
        for b in lista:
            assert (b+16*a)%9==0
            r = -((b+16*a)//9+1)*pow(2,-20,9)%9
            hallados |= 1<<r
            if antes & (1<<r):
                continue
            assert ahora-antes==1<<r
            v = (r-t)*pow(2,16-h,9)%9
            e = t+(v<<(h-16))
            n0 = a+M*e
            m = (64*n0+4*b-45)//81
            assert 0<m<n0 and m%8==7 and 81*m==64*n0+4*b-45
            y = x+3**(w+2)*v
            assert avanzar(m,h+6)==(y,w+4)
            assert avanzar(n0,h)==(y,w)
            tabla[a,b,r].append((h,t,e,m))
            por_b[b].update(altas=1,brutas=1<<(30-h))
            piezas[b].add(a)
            for u in range(t,1<<14,1<<(h-16)):
                assert (a,r,u) not in celdas
                celdas.add((a,r,u))
        assert hallados==ahora
        assert (base & antes)==base and (antes & ahora)==antes
    assert all(v==0 for v in nuevos.values())
    assert sum(map(len,tabla.values()))==len(repeticiones)
    print('ramas',len(repeticiones),'padres',len(set(a for a,b,r in tabla)),
          'celdas brutas',len(celdas))
    print('b C n_mod81 m_inicial g d altas padres brutas fuera_F2 fuera_tres netas16_F2 netas16_tres')
    anteriores = {}
    for a,b,r in sorted(tabla):
        if a not in anteriores:
            vivos,libres = filtro16(a,r)
            assert vivos+sum(padres[a][1:])==3**14
            anteriores[a] = r,libres
        else:
            r0,libres = anteriores[a]
            if r0!=r:
                _,libres = filtro16(a,r)
        for h,t,e,m in tabla[a,b,r]:
            for u in range(t,1<<14,1<<(h-16)):
                paso = filtro30(a,r,u)
                assert paso!=2
                por_b[b].update(f2=paso>0,tres=paso==3,neto2=libres*(paso>0),
                                neto3=libres*(paso==3))
                if a==248743 and h==26:
                    por_b[b].update(ejemplos=1,pasan=paso==3,fuera=libres*(paso==3))
    for b,c in sorted(por_b.items()):
        C = 4*b-45
        l = (-C*pow(64,-1,81))%81
        m = (64*l+C)//81
        x,p = avanzar(m+64,6)
        g = p-4
        d = x-3**g*(l+81)
        print(b,C,l,m,g,d,c['altas'],len(piezas[b]),c['brutas'],c['f2'],
              c['tres'],c['neto2'],c['neto3'])
    suma = sum(por_b.values(),Counter())
    print('total',suma['f2'],suma['tres'],suma['neto2'],suma['neto3'])
    print('ejemplo 248743 en 26',suma['ejemplos'],suma['pasan'],suma['fuera'])
    return tabla

def milesimas(b, f, k, e0, inicial):
    s = inicial
    for e in range(1,k+1):
        v = 0
        while v+e<=k and 100*b*2**(v+e)>101*f*3**v:
            v += 1
        if v+e>k:
            return e-1,s
        w = Fraction(1000*b*2**(v+e-1),f*3**v)
        if e>e0:
            s += -(-w.numerator//w.denominator)
    raise AssertionError


def control():
    print('pares y milésimas',milesimas(1,1,116,5,631),milesimas(9,16,120,0,0))
    x,w = avanzar(PILOTO,16)
    assert Fraction((x+1)*2**16,3**w)-(PILOTO+1) <= Fraction(631,1000)
    admitidos = []
    for k in range(-30,30):
        u = 377569+k
        for i in range(21):
            y,v = avanzar(u,i)
            if y<PILOTO and 3**v*2**(20-i)<=M:
                break
        else:
            admitidos.append(k)
    assert admitidos==[-18,0]
    print('desplazamientos sin caída inicial',*admitidos)


if __name__=='__main__':
    p = ArgumentParser()
    for campo in ('padres','tramos','ramas','totales','referencia','fichas'):
        p.add_argument('--'+campo,type=Path,required=True)
    args = p.parse_args()
    padres = {a:f for a,*f in (map(int,l.split()) for l in args.padres.read_text().splitlines())}
    assert len(padres)==6800
    control()
    nuevos = revisar_cortes(args,padres)
    familias = altas(args,nuevos,padres)
    with args.fichas.open('w') as archivo:
        print('a,b,r,h,t,e,m',file=archivo)
        for clave,datos in sorted(familias.items()):
            for fila in sorted(datos):
                print(*clave,*fila,sep=',',file=archivo)
