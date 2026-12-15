"""Control independiente de las primeras visitas con margen uniforme."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import re
import sqlite3

from arbol_fase3 import hojas, leer
from control_bandas_fase3 import FECHA
from control_cinco_fase3 import tabla
from control_coste import recuperar
from control_franjas import arista, construir, hijos, tapado
from control_marca_cuatro import filas
from control_reinicios import paso
from control_visita import encerrar, sucesores
from margenes_fase3 import CORTES, MARGENES, ganancias, proyectar


def salidas():
    # Explorar las dos paridades cinco veces, sin suponer que hay
    # una fusión dentro de esos cinco pasos.
    franjas = construir()
    previas = filas(franjas)

    def bloqueada(z,c,l,h,k):
        if l>h or tapado(franjas,z,c,l,h):
            return True
        return bool(k and c) and all(bloqueada(j,d,u,v,k-1)
            for j,d,u,v,_ in hijos(z,c,l,h))

    antes = Counter()
    despues = Counter()
    for (z,c,t),bandas in previas.items():
        for l,h in bandas:
            for j,d,u,v,a in hijos(z,c,l,h):
                w = 41*(3**a*t+a)%81
                if a or w%3!=2 or bloqueada(j,d,u,min(v,750),0):
                    continue
                clave = j,d,w
                antes[clave] += 1
                if not bloqueada(j,d,u,min(v,750),5):
                    assert clave not in previas and (v<=643 or w==47)
                    despues[clave] += 1
    assert len(antes)==14 and len(despues)==7
    print('Ternas antes y después de cinco pasos de control',len(antes),sorted(despues))
    grafo = sucesores(franjas,encerrar(franjas))
    cuentas = dict.fromkeys(grafo,1)
    for k in range(1,61):
        nuevas = {s:sum(cuentas.get(v,0) for v in ramas.values()) for s,ramas in grafo.items()}
        if k==19:
            factor = max(Fraction(nuevas[s],n) for s,n in cuentas.items() if n)
            assert all(2*nuevas[s]<=3*n for s,n in cuentas.items())
            print('Caminos de 18 y razón máxima hacia 19',sum(cuentas.values()),factor)
        cuentas = nuevas
    modulo = 27<<60
    cota = 77317*3**42//2**42
    r = 6000000000000000000
    assert sum(cuentas.values())<=cota
    assert 1000000*((81+cota)*modulo+10*cota*r)<r*modulo
    print('Caminos de 60, cota del código y módulo',sum(cuentas.values()),cota,modulo)


def evaluar(r,x,i,p):
    # Invertir desde cada clase de origen de j bits. Comprobar la
    # constante en el resto mínimo y el coeficiente de cada rama.
    umbrales = []
    vale = 10001
    for j in range(1,6):
        for a in range(j+1):
            d = 3**a
            s,t = divmod(x,d)
            b = 3**(p-a)<<j
            for v in tabla(j).get((a,t),()):
                m = (s<<j)+v
                assert m>0
                q = max(10000*m//r,10000*b//(1<<i))+1
                vale = min(vale,q)
        if j in (1,4,5):
            umbrales.append(vale)
    return umbrales


def por_bits(hasta):
    # La continuación hasta H depende de los pesos y la diferencia.
    # Antes de la primera visita de cuatro, añadir el resto y, si
    # cinco llegó antes, sus dos umbrales.
    colas = {}

    def ampliar(i,p,q,x,y):
        for bit in (0,1):
            u,v = x+bit*3**p,y+bit*3**q
            a,b = p+u%2,q+v%2
            if 3**a<1<<i or 2*3**max(a,b)>17<<i:
                continue
            X,Y = paso(u),paso(v)
            c = 3**max(0,a-b)*Y-3**max(0,b-a)*X
            if (a==b and X==Y) or (-1<=a-b<=3 and 1<=c<=28):
                yield bit,a,b,c,X,Y

    def continuar(i,p,q,c,x,y):
        if not c:
            return ((i,1),)
        if i==hasta:
            return ()
        clave = i,p,q,c
        if clave not in colas:
            hist = Counter()
            for _,a,b,d,u,v in ampliar(i+1,p,q,x,y):
                hist.update(dict(continuar(i+1,a,b,d,u,v)))
            colas[clave] = tuple(hist.items())
        return colas[clave]

    capa = [(1989627,14,13,4537745,1512583,None,1)]
    grupos = defaultdict(Counter)
    for i in range(22,hasta+1):
        sig = {}
        for r,p,q,x,y,previa,n in capa:
            for bit,a,b,c,X,Y in ampliar(i,p,q,x,y):
                resto = r+(bit<<(i-1))
                finales = continuar(i,a,b,c,X,Y)
                if not finales:
                    continue
                uno,cuatro,cinco = evaluar(resto,X,i,a)
                primera = previa or ((cuatro,cinco) if cinco<=10000 else None)
                if cuatro<=10000:
                    for h,m in finales:
                        grupos[h,4][uno,cuatro] += n*m
                        grupos[h,5][primera] += n*m
                    continue
                clave = a,b,c,X%243,primera
                sig.setdefault(clave,[resto,a,b,X,Y,primera,0])[-1] += n
        capa = sig.values()
        if not capa:
            break
    assert not capa
    return grupos


def buscar():
    # Buscar pendientes compatibles con el primer adelanto de cuatro.
    # El filtro propone palabras. La comprobación de cada sitio se hace aparte.
    p = 0
    for i in range(22,2446):
        while 2*3**p<=3<<i:
            p += 1
        if 8964*27*(1<<i)<160000*3**p and 1000000*3**p<=1512821<<i:
            break
    assert (i,p)==(2445,1543)
    x = 1989627
    inicial = ''
    for _ in range(21):
        inicial += str(x%2)
        x = paso(x)
    capa = {(14,2,4,x%243):inicial}
    potencias = [3**k for k in range(p+4)]
    for k in range(22,i+1):
        sig = {}
        for (peso,z,c,t),w in capa.items():
            for a in (0,1):
                j,d = arista(z,c,a)
                u = peso+a
                if not (0<=j<=4 and 1<=d<=28):
                    continue
                if potencias[u]<1<<k or 2*potencias[u+int(j==0)]>17<<k:
                    continue
                r = (3**a*t+a)*122%243
                num,den = ganancias(r)[2]
                if (den*potencias[u]<num<<k)==(k==i):
                    sig.setdefault((u,j,d,r),w+str(a))
        capa = sig
    cola = '10110110110110110011101101101101101001101'
    return recuperar(capa[p,0,11,209]+cola)


def ejemplo():
    fuente = Path(__file__).with_name('MargenEjemplo.lean').read_text(encoding='utf-8')
    n = int(re.search(r'def origen : Nat := (\d+)',fuente)[1])
    assert buscar()==n
    x,y,p,q = n,n+1,0,0
    for i in range(2487):
        assert n<=x and 2*max(x,y)<=17*n and (x==y)==(i==2486)
        if i<=2445:
            pre = [x]
            menores = []
            for j in range(1,min(i,15)+1):
                pre = [2*t for t in pre]+[(2*t-1)//3 for t in pre if t%3==2]
                menores.extend((j,u) for u in pre if 0<u<n)
            if i<2445:
                assert not menores
            else:
                [(j,u)] = menores
                assert j==4 and 8964*n<10000*u<8965*n and x%81==47
                print('Testigo, bits de n, i, p, j, parte entera de 10⁶u/n',n.bit_length(),i,p,j,1000000*u//n)
        if i==2486:
            assert p==q==1569
            break
        p,q = p+x%2,q+y%2
        x,y = paso(x),paso(y)


def verificar(base,hasta):
    salidas()
    ejemplo()
    referencia = por_bits(hasta)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
        indices = [h for h, in db.execute(
            'SELECT DISTINCT indice FROM fase3firmas WHERE fecha=? AND indice<=? ORDER BY indice',
            (FECHA,hasta))]
        assert set(referencia)=={(h,j) for h in indices for j in (4,5)}
        for h in indices:
            datos = leer(db,FECHA,h,firmas=True)
            for serie in MARGENES:
                j = 4 if serie=='abc_tamano_cuatro' else 5
                nodos = proyectar(datos,serie)
                cuentas = Counter()
                for r,n,fila in hojas(nodos,margenes=True):
                    cuentas[fila[5:]] += n
                assert cuentas==referencia[h,j]
                total = sum(cuentas.values())
                critico = max(c for f,c in cuentas)
                extremos = sum(v for (f,c),v in cuentas.items() if c==critico)
                print('H, J, clases, umbral máximo, clases que lo exigen',h,j,total,critico,extremos)
                sql = 'SELECT plazo,total,formula,copa FROM fase3variaciones WHERE fecha=? AND indice=? AND serie=? ORDER BY plazo'
                filas = db.execute(sql,(FECHA,h,serie)).fetchall()
                assert [v[0] for v in filas]==list(CORTES)
                for k,t,f,c in filas:
                    assert total==t
                    assert f==sum(n for (a,b),n in cuentas.items() if a<=k)
                    assert c==sum(n for (a,b),n in cuentas.items() if b<=k)


if __name__=='__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base',required=True,type=Path)
    lector.add_argument('--hasta',required=True,type=int,choices=(80,88,107,126,145,164,172,191,210,229,248,256))
    opciones = lector.parse_args()
    verificar(opciones.base,opciones.hasta)
