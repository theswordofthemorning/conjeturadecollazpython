"""Decidir las entradas durante otra racha y verificarlas con trayectorias."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from control_espera29 import trayectoria
from control_salida_ocho import escribir
from verificar_salida_ocho import adelantar

AQUI = Path(__file__).resolve().parent
CASOS = ((15,27495),(19,8165),(22,1447719),(25,4978549))


def tiempo(e,d):
    if e<0 or d<0 or d>=2**e:
        return None
    j = 0
    limite = 4*e
    while d and e and j<limite:
        if d%2:
            e -= 1
            d //= 2
        else:
            d = 3*d//2
        j += 1
    return j if not d and not e else None


def comparar(h,W):
    N = 1<<h
    y,u = trayectoria(W-1,h)
    D = N*(y+1)-3**u*W
    filas = []
    for k in range(1,h-u+2):
        vecino = W*pow(3,-k,N)%N
        Y,v = trayectoria(vecino-1,h)
        dy = (Y+1)*N-3**v*vecino
        e = v-u-k
        d = None
        if e>=0:
            d,r = divmod(3**e*D-dy,N)
            assert not r
        j = tiempo(e,d)
        derecha = e==1 and dy==3*D-(2-y%3)*N
        izquierda = e==-1 and 3*dy==D+(2-y%3)*N
        filas.append([k,v,e,d,j,izquierda,derecha])
    return D,u,y%3,filas


def leer(h,W,padres,salida,esperas):
    D,u,c,filas = comparar(h,W)
    print('h, W, peso, D, c',h,W,u,D,c)
    print('k, e, diferencia, fecha',[(k,e,d,j) for k,v,e,d,j,l,r in filas if e>=0])
    tiempos = Counter()
    copa = 0
    for padre,disponibles in padres.items():
        grupo = [fila for fila in filas if fila[0] in disponibles or fila[0]>=8]
        t = min((j for k,v,e,d,j,l,r in grupo if j is not None),default=None)
        tiempos[t] += 1
        copa += int(any(fila[5] for fila in grupo) and any(fila[6] for fila in grupo))
    print('Primera fecha en la racha si ésta dura lo suficiente, clases',list(tiempos.items()))
    print('Con ambos lados en h',copa)
    s = 4*(h-u)+22
    controles = []
    for a in esperas:
        # Partir del padre 27. Levantar una cifra por vez sobre el propio
        # origen y tomar los pasos de T hasta leer el primer par siguiente.
        n = 27
        M = 589824
        for i in range(s):
            if adelantar(n,16+i)%2==0:
                n += M
            M *= 2
        for i in range(h):
            if ((adelantar(n,16+s)+1-W)>>i)&1:
                n += M
            M *= 2
        H = 16+s+h
        for i in range(a+1):
            if adelantar(n,H+i)%2!=int(i<a):
                n += M
            M *= 2
        X = adelantar(n,16)+1
        q,r = divmod(X,1<<s)
        assert not r and q%2
        real = adelantar(n,16+s)+1
        assert real==3**s*q and real%(1<<h)==W
        z = adelantar(n,H)
        assert (z+1)%(1<<(a+1))==1<<a
        assert z%3==c
        ganan = []
        for k,v,e,d,j,l,r in filas:
            x = real//3**k-1
            y = adelantar(x,h)
            assert (3*y+c==z)==l and (y==3*z+c)==r
            if e>=0:
                assert 3**e*(z+1)-(y+1)==d
            llegada = next((i for i in range(a+1) if adelantar(y,i)==adelantar(z,i)),None)
            assert llegada==(j if j is not None and j<=a else None)
            if llegada is not None and (k in padres[27] or k>=8):
                ganan.append((llegada,k))
        controles.append([a,n,min(ganan) if ganan else None])
    escribir(salida,dict(h=h,W=W,u=u,D=D,c=c,s=s,niveles=filas,controles=controles))


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--esperas',nargs='+',type=int,required=True)
    args = parser.parse_args()
    padres = {r:{k for k,v in enumerate(fila,1) if v} for r,*fila in
              map(json.loads,(AQUI/'vecinos_20261215.jsonl').read_text().splitlines())}
    assert len(padres)==6800
    with (args.salida/'diferencias_20261215.jsonl').open('w') as salida:
        for h,W in CASOS:
            leer(h,W,padres,salida,args.esperas)
    print('Esperas verificadas sobre orígenes del padre 27',args.esperas)
