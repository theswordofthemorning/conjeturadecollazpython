"""Comprobar las siete funciones sobre X y el cruce íntegro hasta q=7."""
from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter, defaultdict
from pathlib import Path
import csv

from combinar30 import cargar
from contraste30 import N0, PASO, contar, planos, sitio, tres


def avanzar(x,h):
    w=0
    for _ in range(h):
        w += x%2
        x = (3*x+1)//2 if x%2 else x//2
    return w,x


def fichas(lean):
    lista=literal_eval(lean.read_text().split("def tabla : List Fila := ",1)[1].split("def sitio",1)[0])
    assert len(lista)==19 and len({(g,s-r) for q,k,b,m,g,s,r in lista})==7
    for q,k,b,m,g,s,r in lista:
        assert (q,k) in ((5,11),(7,14)) and b<3**q and 0<m<N0+PASO*b
        assert avanzar(m,16+k)==(13+q+g,3**g*(574085+1594323*b)+s-r)
    return lista


def evaluar(origen,g,d,pasos):
    x,y=origen,3**g*origen+d
    for j in range(pasos+1):
        if g==0 and y==x:
            return 0,j
        if j==pasos:
            if g==1 and y==3*x+x%3:
                return 1,j
            if g==-1 and y==x//3:
                return -1,j
            return None,j
        g+=y%2-x%2
        x=(3*x+1)//2 if x%2 else x//2
        y=(3*y+1)//2 if y%2 else y//2


def visitar(a,signo,lista,recibos):
    w,x=sitio(a,16)
    assert w==11
    completas=(1<<3**7)-1
    for limite in (0,1,2,3,4,5,6,7):
        mascaras={0:0,-1:completas if signo=="<" else 0,1:completas if signo==">" else 0}
        for f in lista:
            q,k,b,m,g,s,r=f
            if q>limite:
                continue
            delta,j=evaluar(x,g,s-r,14)
            if delta is not None:
                patron=sum(1<<z for z in range(b,3**7,3**q))
                if limite==7 and delta==0:
                    assert patron & mascaras[0] == 0
                    t=a+2**14*((b-a)*pow(2,-14,3**q)%3**q)
                    u=(t-b)//3**q
                    w0,y0=avanzar(N0+PASO*t,16+j)
                    z=m+2**(16+k)*u
                    assert 0<z<N0+PASO*t and avanzar(z,16+k+j)==(w0+2+q,y0)
                    recibos[f].append((a,j,t,z))
                mascaras[delta]|=patron
        c,i,d = (mascaras[delta] for delta in (0,-1,1))
        yield c,(i&d)&~c,i&~(c|d),d&~(c|i),completas&~(c|i|d)


def ejecutar(lean,cruce,salida):
    lista=fichas(lean)
    datos=cargar(cruce)
    c,i,d=list(tres(0,16,14))[-1]
    base=((1<<3**14)-1)^(c|(i&d))
    pesos=planos(base,14)[7]
    recibos=defaultdict(list)
    for a,filas in datos.items():
        for q,mascaras in enumerate(visitar(a,filas[0][0],lista,recibos)):
            se_espera=filas[q][2:]
            aparece=tuple(contar(v,pesos) for v in mascaras)
            assert se_espera==aparece, (a,q,se_espera,aparece)
    print("Cinco columnas filtradas por el presupuesto antiguo de 16 verificadas",len(datos)*8)
    print("q k b m g d C longitud celdas_en_14trits")
    total=0
    asignadas=Counter()
    claves=set()
    with salida.open("w",newline="") as f:
        escritor=csv.writer(f,lineterminator="\n")
        escritor.writerow(["b","a","h","t","m"])
        for ficha,recibos_b in sorted(recibos.items()):
            q,k,b,m,g,s,r=ficha
            assert q==7
            vivos=contar(1<<b,pesos)
            assert vivos
            for a,h,t,z in recibos_b:
                assert (a,b) not in claves
                claves.add((a,b))
                asignadas[a]+=1
                escritor.writerow([b,a,h,t,z])
            constante=3**(2+q)*m-2**k*(N0+PASO*b)
            print(q,k,b,m,g,s-r,constante,len(recibos_b),len(recibos_b)*vivos)
            total+=len(recibos_b)*vivos
    assert len(recibos)==4 and len(claves)==355 and total==689300
    print("Parejas",len(claves),"ramas",len(asignadas),"combinaciones libres de la prueba del paso 16",total)
    print("Número de fórmulas por rama",sorted(Counter(asignadas.values()).items()))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Activar los controles de assert")
    p=ArgumentParser()
    for nombre in ("lean","cruce","salida"):
        p.add_argument("--"+nombre,type=Path,required=True)
    ejecutar(**vars(p.parse_args()))
