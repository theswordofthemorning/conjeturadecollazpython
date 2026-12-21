"""Codex B. Compara las dos vías sobre una colección reproducible, sin calcular la cobertura."""
from pathlib import Path
from random import Random
from sys import argv
from subprocess import run
from hashlib import sha256

def alta(x,j):
    w=0
    for i in range(1,j+1):
        w+=x%2
        x=(3*x+1 if x%2 else x)//2
        if 3**w<=2**i:
            return False
    return True

def escribir(p,j):
    bits=1<<(j-16)
    k=set(sorted(Random(j*3203).sample(range(bits),8192)))
    k.update(bits-1-(1<<a) for a in range(j-16))
    k.update((0,1,bits-1))
    activos=[(q<<16)+65535 for q in sorted(k) if alta((q<<16)+65535,j)]
    assert max(activos)==2**j-1
    with p.open("w") as f:
        for x in activos:
            print(x,1,1,0,file=f)
    return activos

if __name__=='__main__':
    programa=Path(argv[1]).resolve()
    destino=Path(argv[2])
    destino.mkdir()
    for j in range(34,39):
        f=destino/'entrada'
        g=destino/'listas'
        xs=escribir(f,j)
        r=run([str(programa),str(j),"2",str(f),str(g)],check=True,capture_output=True)
        assert [int(a.split()[0]) for a in r.stdout.splitlines()]==xs
        h=sha256(r.stdout+g.read_bytes()).hexdigest()
        print(j,len(xs),max(xs),h)
    y=3**36-1
    a,r=divmod((y<<9)-1,3)
    assert r==0 and a>=2**64
    print('R en 35, antes y después de deshacer nueve pasos',y,a)
