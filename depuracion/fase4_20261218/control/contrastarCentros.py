"""Contraste por bloques de paridad, contraparte de centrosGlobal.cpp."""
from argparse import ArgumentParser
from fractions import Fraction
from math import ceil,floor
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from inicioDesdeCero import escribir

M = 16384
PRIORIDAD = [(4,729),(5,1458),(2,1215),(3,162),(5,2187),(6,729),
             (6,1458),(4,486),(5,972),(3,1458),(4,324)]
TRES = [3**w for w in range(64)]
PISO = [next(w for w,p in enumerate(TRES) if p>1<<j) for j in range(44)]
DELTA = Fraction(65536,3**17)
C = Fraction(5,8)


def cargar(ruta,inicio):
    tabla=(ruta/f'desde{inicio}.bin').read_bytes()
    minimo,ancho,modos=(10,17,2) if inicio==16 else (21,22,4)
    assert len(tabla)==ancho*modos*(M+2)*48

    def acumulada(w,z,n,pendiente=False):
        if n<0:
            return 0
        assert minimo<=w<minimo+ancho and (z!=0 or w==10)
        modo=int(z==1) if inicio==16 else 2*(z==1)+int(pendiente)
        j=((modo*ancho+w-minimo)*(M+2)+min(n,M+1))*48
        return int.from_bytes(tabla[j:j+48],'little')

    return acumulada


def prefijos():
    # Coordenada actual dada por los bits de paridad, usando diferencias D.
    def visitar(j,w,e,rivales,codigo):
        if j==32:
            yield codigo
            return
        for bit in (0,1):
            wx=w+bit
            ax=3*e if bit else e+(1<<j)
            if wx<PISO[j+1] or 8*ax>5*TRES[wx]:
                continue
            otros=set()
            for wy,ay,d in rivales:
                b=(bit+d)%2
                p=wy+b
                t=3*ay if b else ay+(1<<j)
                if p<PISO[j+1] or 8*t>5*TRES[p]:
                    continue
                g=wx-p
                nd=TRES[max(0,-g)]*ax-TRES[max(0,g)]*t
                assert not nd%(2<<j)
                d=nd>>(j+1)
                if g<=0 and 0<=d<1<<-g:
                    break
                otros.add((p,t,d))
            else:
                yield from visitar(j+1,wx,ax,otros,codigo+(bit<<(j-16)))

    return set(visitar(16,16,0,[(w,0,0) for w in range(10,16)],0))


def interseccion(g,d,admitidos,acum):
    # En este cruce se recupera la palabra de Y a partir de la de X.
    u=Fraction(65536*d,3**16)
    lo,hi=max(0,ceil(1024*(u-DELTA))-150),floor(1024*(u+C))
    assert d%TRES[g]==0 and hi<=M
    z0=(-1-d//TRES[g])%3
    antes=despues=0
    for codigo in range(65536):
        wx,w,z,resto=16,16-g,z0,d
        veto=False
        gasto=0
        for j in range(16,32):
            bit=(codigo>>(j-16))%2
            b=(bit+resto)%2
            veto=veto or w==PISO[j]
            if not b:
                if (veto and z==1) or w<PISO[j+1]:
                    break
                gasto+=(1<<(10+j))//TRES[w]
                if gasto>hi:
                    break
            veto=veto and z==2
            z=2 if b else 3-z
            previo=max(w-wx,0)
            wx+=bit
            w+=b
            a=max(w-wx,0)
            t=max(wx-w,0)
            num=TRES[a-previo+bit]*resto+(1-bit)*TRES[a]-(1-b)*TRES[t]
            assert num%2==0
            resto=num//2
        else:
            n=acum(w,z,hi-gasto,veto)-acum(w,z,lo-1-gasto,veto)
            antes+=n
            if codigo in admitidos:
                despues+=n
    return g,d,antes,despues


def bloques(ancho):
    # Cada paridad fija el cambio de resto tras la primera impar.
    salida=[]
    for u in range(1<<ancho):
        w=0
        maximo=Fraction(1)
        tope=None
        piso=None
        z=2
        for j in range(ancho):
            bit=u%2
            if z==1 and bit==0 and piso is not None:
                if tope is None or piso>tope:
                    tope=piso
            if z==1:
                piso=None
            z=2 if bit else 3-z
            u=(3*u+1)//2 if bit else u//2
            w+=bit
            r=Fraction(1<<(j+1),TRES[w])
            maximo=max(maximo,r)
            if j+1<ancho and (piso is None or r>piso):
                piso=r
        salida.append((u,w,maximo,tope,piso))
    return salida


def centros(a,i,acum,base,bloque,ancho):
    # El representante se toma en t=0. Para la primera docena de
    # pasos la tabla guarda el mayor cociente R y sus avisos.
    lam=Fraction(1<<(4+i),9)
    k=20+i
    entero,fraccion=divmod(lam*a*65536,1)
    pares=143+i
    bajo=ceil(-lam*C-fraccion)
    alto=floor(lam*(Fraction(pares,2)+DELTA)-fraccion)
    umbral=[]
    for j in range(k+1):
        umbral.append(next(w for w,t in enumerate(TRES) if lam*t>=1<<j))
    paso=[]
    for u,w,r,tope,piso in bloque:
        if r>lam or tope is not None and 3*tope>lam:
            paso.append(None)
        else:
            paso.append((u,w,piso is not None and 3*piso>lam))
    pos=ceros=no=suma=clips=total=0
    X=a*TRES[16]
    for y in range((entero-1-alto)|1,entero-bajo,2):
        r=paso[y%len(paso)]
        if r is None:
            continue
        z,w,veto=r
        z+=TRES[w]*(y>>ancho)
        for j in range(ancho,k):
            veto=veto or w==umbral[j]
            if z%3==1:
                if veto and not z%2:
                    break
                veto=False
            w+=z%2
            if w<umbral[j+1]:
                break
            z=(3*z+1)//2 if z%2 else z//2
        else:
            g=18-w
            D=TRES[max(-g,0)]*X-(z+1)*TRES[max(g,0)]
            if D==0:
                if g>0:
                    pos+=1
                else:
                    ceros+=1
                continue
            div=TRES[16+max(0,-g)]
            num=65536*D
            if num*8< -5*div or (2*num-pares*div)*TRES[17]>2*div*65536:
                continue
            suma+=D
            no+=1
            if w>28:
                v=base
            else:
                u=Fraction(num,div)
                lo=max(0,ceil(1024*(u-DELTA))-pares)
                hi=floor(1024*(u+C))
                assert lo<=hi
                v=acum(w-2,z%3,hi)-acum(w-2,z%3,min(M,lo-1))
            clips+=v>=base
            total+=min(base,v)
    return a,i,bajo,alto,pos,ceros,no,suma,clips,total


def main(datos,destino,corte):
    assert 1<=corte<=15
    admitidos=prefijos()
    assert len(admitidos)==25339
    alta=cargar(datos,32)
    escribir(destino/'interseccion.csv','g D antes despues',
             (interseccion(g,d,admitidos,alta) for g,d in PRIORIDAD))
    base=int(next(l.split()[1] for l in (datos/'base.txt').read_text().splitlines()
                  if l.startswith('neta ')))
    corta=cargar(datos,16)
    t=bloques(12)
    escribir(destino/'centros.csv','a i desde hasta positivos ceros otros sumaD recortados gasto',
             (centros(a,i,corta,base,t,12) for a in (1,4,5,7,8) for i in range(corte)))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--datos',type=Path,required=True)
    p.add_argument('--destino',type=Path,required=True)
    p.add_argument('--corte',type=int,required=True)
    op=p.parse_args()
    main(op.datos,op.destino,op.corte)
