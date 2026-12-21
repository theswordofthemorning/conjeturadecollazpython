"""Ganancia por familia disjunta después de quitar prefijos y columnas anteriores."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir, camino
from cruceRamas import resumen


def calcular(op):
    d = op.salida
    e = op.evidencia
    valores = {}
    for fuente in (op.bajas,op.altas,op.final):
        for linea in fuente.read_text().splitlines():
            j,w,z,f,n = map(int,linea.split())
            if not w:
                assert (j,z,f)==(68,0,0)
                continue
            assert 0<=n<=2**(389-j)
            assert valores.setdefault((j,w,z,f),n)==n
    with (d/'respuestas').open('w') as f:
        for nombre in ('largas','cortas'):
            for l in (d/nombre).read_text().splitlines():
                clave = tuple(map(int,l.split()))
                print(*clave,valores[clave],file=f)
    previos = {(v['padre'],v['nivel']):v['abiertas'] for v in leer(op.previo)}
    tabla = {(v['padre'],v['nivel'],v['fijos']):v for v in leer(op.columnas)}
    assert len(previos)==102000 and len(tabla)==102036
    padres = defaultdict(list)
    for r,b in sorted(previos):
        if not b:
            padres[r%65536].append(r)
    exclusiones = Counter()
    for r,t,p,w,z,f in (v.values() for v in leer(d/'exclusiones.csv')):
        exclusiones[r,t]+=valores[34,w,z,f]
    previas = leer(e/'sociosMinimos.csv')+leer(e/'sociosCompletos.csv')
    usadas = []
    saldo = []
    ganancias = Counter()
    propios = set()
    activas = set()
    for v in leer(d/'familias.csv'):
        r,t,tipo,j,_,x,i,s,w,z,f = v.values()
        assert x==(r+589824*t)%2**j
        ruta,_ = camino(x,i+1)
        assert 16<=i<j and all(a%3==2 for a in ruta[16:i])
        assert ruta[i]%3==1 and ruta[i]%2==s
        assert all((x-a)%2**min(j,b) for a,b in usadas)
        usadas.append((x,j))
        assert all((x-a)%2**j for a in (652644807919,142411890281151))
        solapan = {}
        for v in previas:
            if (x-v['origen'])%2**min(j,max(v['j'],16)):
                continue
            assert v['tritos']==14 and v['j']<=16 and v['padre'] not in solapan
            solapan[v['padre']]=v['tritos']
        total = valores[j,w,z,f] if w else 0
        cuenta = total-exclusiones[r,t]
        assert cuenta >= 0
        if cuenta:
            activas.add((r,t))
        campo = 'izquierda' if s else 'derecha'
        for a in padres[r%65536]:
            for b in range(15):
                def columnas(n):
                    g=tabla[a,b,n]
                    return g['libre']+g[campo]
                m = columnas(0)
                if a in solapan and b>=solapan[a]:
                    m -= columnas(solapan[a])
                assert 0<=m<=3**b
                if a==r and b==0 and m*cuenta:
                    propios.add((r,t))
                ganancias[a,b]+=m*cuenta
                saldo.append((r,t,a,b,total,exclusiones[r,t],m,m*cuenta))
    assert propios=={(v['padre'],v['t']) for v in leer(d/'orden.csv') if not v['grupo']}
    assert len(saldo)==90*75
    print('Familias con resto binario',len(activas),'en su propio padre',len(propios))
    escribir(d/'saldo.csv','base t padre nivel completas parejas columnas descuento',saldo)
    union = []
    detalle = []
    anteriores = leer(e/'peso69/union.csv')
    for b in range(15):
        base = {r:a for (r,k),a in previos.items() if k==b}
        actual = {r:a-ganancias[r,b] for r,a in base.items()}
        assert max(base.values())==anteriores[b]['abiertas'] and sum(base.values())==anteriores[b]['suma']
        supera = sum(a*10**7<3**b<<373 for a in actual.values())
        union.append((*resumen(b,actual,base),supera))
        assert all(a<=(3**b << 373) and (not b or a<=3*prev[r]) for r,a in actual.items())
        prev=actual
        detalle.extend((r,b,a) for r,a in sorted(actual.items()))
        if b in (0,14):
            print('Nivel',b,'peor',union[b][1],'cobertura y media',*union[b][7:9],
                  'mejoran',union[b][9],'superan',supera,'ganancia total',union[b][6])
    escribir(op.detalle,'padre nivel abiertas',detalle)
    escribir(d/'union.csv',' '.join(leer(e/'racha/unionRacha.csv')[0])+' superan',union)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for c in ('evidencia','bajas','altas','final','columnas','salida','previo','detalle'):
        p.add_argument('--'+c,type=Path,required=True)
    calcular(p.parse_args())
