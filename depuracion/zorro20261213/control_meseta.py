"""Estabilidad general por inversas y por imágenes de todos los menores."""
from argparse import ArgumentParser
from collections import Counter

from control_rama_impar import inversas


def iterar(n,h):
    p = 0
    for _ in range(h):
        par = n%2
        n = (3*n+1)//2 if par else n//2
        p += par
    return n,p


def valoracion(x):
    assert x>0
    return (x&-x).bit_length()-1


def limite(b):
    k = 0
    while 2**(k+1)*3**b>=3**(k+1):
        k += 1
    assert k<=3*b
    return k


def visitas(n,h,y,p,cotejo=None):
    def existe(u,q):
        visto = any(0<m<n for m,j,b in inversas(u,q,h))
        if cotejo is not None:
            directo = any(m<n and w<=q and 2**j*3**(q-w)<=9*2**h
                          for m,j,w in cotejo.get(u,()) if j<=h+3)
            assert visto==directo,(n,h,y,p,u,q)
        return visto
    f = existe(y,p)
    c = y%3==2 and existe((y-2)//3,p-1) and existe(3*y+2,p+1)
    return f,c


def censo(nmax,hmax):
    inicios = []
    tope = 0
    for n in range(1,nmax+1):
        for h in range(hmax+1):
            y,u = iterar(n,h)
            a = valoracion(y+1)
            if a:
                inicios.append((n,h,y,u,a))
                tope = max(tope,h+a+3)
    # Cada par (sitio,peso) conserva el menor m y reloj que lo alcanza.
    primeros = {}
    for m in range(1,nmax):
        x,w = m,0
        for j in range(tope+1):
            anteriores = primeros.setdefault(x,[])
            if not any(j0<=j and w0==w for m0,j0,w0 in anteriores):
                anteriores.append((m,j,w))
            w += x%2
            x = x//2+(x+1 if x%2 else 0)
    tabla = Counter()
    limite_visto = [0,0]
    tras = [0,0]
    total = 0
    for n,h,y,u,a in inicios:
        b = h-u
        k,t = limite(b),limite(b+1)+1
        estados = []
        for l in range(a+1):
            x,w = iterar(n,h+l)
            assert w==u+l
            estados.append(visitas(n,h+l,x,w+2,primeros))
            for i,corte in enumerate((k,t)):
                assert estados[l][i]==estados[min(l,corte)][i]
                tras[i] += int(l>corte)
                if l and estados[l][i] and not estados[l-1][i]:
                    limite_visto[i] = max(limite_visto[i],l)
            total += 1
        tabla[b] += 1
    print('Censo desde 1 hasta',nmax,'y desde 0 hasta H',hmax)
    print('Inicios, cortes, reloj máximo de visitante',len(inicios),total,tope)
    print('Inicios según cantidad de pares',sorted(tabla.items()))
    print('Cortes posteriores a los límites de F y C₂',*tras)
    print('Última aparición nueva observada desde el inicio, F y C₂',*limite_visto)


def largas(longitud):
    for b in range(8):
        n = ((1<<longitud)-1)<<b
        for l in sorted({1,limite(b),limite(b+1)+1,longitud}):
            u = min(l,limite(b))
            v = min(l,limite(b+1)+1)
            def leer(i):
                return visitas(n,b+i,3**i*2**(longitud-i)-1,i+2)
            f,c = leer(l)
            assert f==leer(u)[0] and c==leer(v)[1]
    print('Rachas de',longitud,'impares tras 0 a 7 pares verificadas.')


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--maximo',type=int,required=True)
    parser.add_argument('--corte',type=int,required=True)
    parser.add_argument('--racha',type=int,required=True)
    args = parser.parse_args()
    assert args.maximo>=1 and args.corte>=0 and args.racha>limite(8)+1
    censo(args.maximo,args.corte)
    largas(args.racha)
