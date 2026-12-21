"""Codex B. Árbol de paridades hasta 34 en cada cabecera con veto de 0."""
from collections import Counter
from csv import DictReader
from pathlib import Path
from sys import argv

def tabla(p):
    return memoryview(p.read_bytes())

def main():
    k=int(argv[1])
    e,parejas,consulta,ganancias=map(Path,argv[2:])
    base=tabla(consulta)
    assert len(base)==13*39366*3*48
    g={i:tabla(ganancias/'ganancia{}'.format(i)).cast('H') for i in range(10,k+2)}
    assert all(len(m)==3**d for d,m in g.items())
    pares=set(int(l.split()[0]) for l in parejas.read_text().splitlines())
    def valor(w,z,f):
        z%=59049
        idx=(((w-22)*39366+z-1-z//3)*3+f)*48
        assert 0<=idx<len(base) and z%3
        return int.from_bytes(base[idx:idx+48],'little')
    def beneficio(z,d):
        return g[d][z%len(g[d])]
    def calcular(r,modo):
        z,w=r,0
        for _ in range(16):
            w+=z%2
            z=(3*z+1 if z%2 else z)//2
        assert w>=14 and (modo==1)==(z%3==2)
        utiles=0
        def busca(j,w,z,f,x):
            nonlocal utiles
            if j==34:
                if x in pares:
                    return 0
                a=valor(w,z,f)
                utiles+=a>0
                return a
            s=7863*w-4961*j
            d=min(k,w)
            if s<=0 or beneficio(z,d)>s:
                return 0
            f|=int(s<=7863)
            if f==3:
                return 0
            v=0
            # x < 2^j. Añadir 2^j invierte la paridad en j y
            # lleva Z a Z+3^w sin alterar ninguna paridad anterior.
            for h,y in ((z,x),(z+3**w,x+(1<<j))):
                bit=h%2
                if h%3==1 and f&(1<<bit):
                    continue
                a=0 if h%3==1 else f
                if bit:
                    if beneficio(3*h+1,d+1)>s+7863:
                        continue
                    if beneficio(h//2,d)>s-4961:
                        a|=1
                    if beneficio(3*h+2,d+1)>s+7863:
                        a|=2
                    if a==3:
                        continue
                v+=busca(j+1,w+bit,(3*h+1 if bit else h)//2,a,y)
            return v
        n=busca(16,w,z,1,r)
        print(r,w,modo,utiles,n,n,0,flush=True)
    for fila in DictReader((e/'avisos.csv').open()):
        r,m,p=map(int,(fila[t] for t in ('binario','modo','peso')))
        if p>=14 and m and r!=65535:
            calcular(r,m)
if __name__=='__main__':
    assert __debug__
    main()
