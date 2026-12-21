"""Contraste por complementos, máscaras de finales y orden de los anteriores."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer
from contrastarRacha import continua


def segunda(op):
    e = op.evidencia
    d = op.salida
    pares = {int(l.split()[0]) for l in op.pares.read_text().splitlines()}
    vigentes = leer(e/'sociosMinimos.csv')+leer(e/'sociosCompletos.csv')
    primeros = {v['padre']:v for v in leer(e/'siguientes/primeros.csv')}
    niveles = {v['padre']:v['finito'] for v in leer(e/'racha/perfilRacha.csv')}
    saltos = {r:[(p['signo'],niveles[r])] for r,p in primeros.items()}
    futuros = {}
    for r,t,b,i,s,k,bits,g in (v.values() for v in leer(d/'orden.csv')):
        x = r+589824*t
        a = any((x-v['origen'])%v['paso_origen']==0 and v['tritos']<=b and
                (v['padre']-r)%65536==0 for v in vigentes)
        if a:
            assert g==1
        elif x%2**34 in pares:
            assert g==2
        elif k<=b:
            assert g==3
        else:
            mascara = sum(2**h for h in range(8) if continua(x+(h<<389)))
            assert mascara==bits and g==(0 if mascara else 4)
        if g==0:
            futuros[r,t]=b
        saltos[r].append((t,b))
    assert len(futuros)==37
    for r,p in primeros.items():
        for k in range(15):
            m = p['nivel'+str(k)]
            assert all(t>=m or b<=k for t,b in saltos[r])
    print('Intervalos hasta cada mínimo comprobados en 102000 niveles', flush=True)
    cuentas = {}
    for s in (op.bajas,op.altas,op.final):
        for l in s.read_text().splitlines():
            *z,c = map(int,l.split())
            if z[1]:
                cuentas[tuple(z)] = c
    perdidas = defaultdict(list)
    for r,t,x,w,z,f in (v.values() for v in leer(d/'exclusiones.csv')):
        perdidas[r,t].append((x,cuentas[34,w,z,f]))
    tabla = {(v['padre'],v['nivel'],v['fijos']):v for v in leer(op.ternarias)}
    familias = {}
    for r,t,a,j,l,x,i,h,w,z,f in (v.values() for v in leer(d/'familias.csv')):
        total = cuentas[j,w,z,f] if w else 0
        fuera = perdidas[r,t]
        if j<34:
            assert {u for u,v in fuera}=={u for u in pares if u%(1<<j)==x}
        else:
            assert not fuera and x%(1<<34) not in pares
        descontar = sum(v for u,v in fuera)
        assert (total>descontar)==((r,t) in futuros)
        afectados = {v['padre'] for v in vigentes if (v['padre']-r)%65536==0
                     and (x-v['origen'])%2**min(v['j'],j)==0 and v['tritos']}
        familias[r,t]=total,descontar,afectados,h
    ganados = Counter()
    filas = set()
    for r,t,u,k,c,a,q,p in (v.values() for v in leer(d/'saldo.csv')):
        clave = r,t,u,k
        assert clave not in filas and r%65536==u%65536
        filas.add(clave)
        x,y,g,h = familias[r,t]
        assert (x,y)==(c,a)
        def bloqueadas(n):
            b=tabla[u,k,n]
            return sum(b[nombre] for nombre in ('d','di','dd','di_d','doble',
                                                 'derecha' if h else 'izquierda'))
        perdidas = bloqueadas(0)
        if u in g and k==14:
            perdidas += 1-bloqueadas(14)
        assert q==3**k-perdidas
        assert p==x*3**k-y*3**k-x*perdidas+y*perdidas
        ganados[u,k]+=p
    assert len(filas)==6750
    viejo = {(f['padre'],f['nivel']): f['abiertas'] for f in leer(op.previo)}
    nuevo = {(f['padre'],f['nivel']): f['abiertas'] for f in leer(op.detalle)}
    assert len(nuevo)==len(viejo)==102000
    assert all(nuevo[p]+ganados[p]==v for p,v in viejo.items())
    for v in leer(d/'union.csv'):
        b = v['cifras']
        N = 3**b<<373
        total = [z for (r,k),z in nuevo.items() if k==b]
        assert v['abiertas']==max(total) and v['suma']==sum(total)
        assert v['superan']==sum(z*10**7<N for z in total)
        assert v['padres_con_ganancia']==sum(c>0 for (r,k),c in ganados.items() if k==b)
    print('Verificados',len(filas),'cruces de familia y',len(nuevo),'saldos')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for c in ('evidencia','salida','pares','ternarias','previo','detalle','bajas','altas','final'):
        p.add_argument('--'+c,type=Path,required=True)
    segunda(p.parse_args())
