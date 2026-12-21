"""Contraste de los centros por exploración literal de los impares en tamaños pequeños."""
from argparse import ArgumentParser
from csv import DictReader
from io import StringIO
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory


def ruta(x, j):
    bits = [0]
    for _ in range(j):
        b = x%2
        bits.append(bits[-1]+b)
        x = ((3*x+1) if b else x)//2
    return x, bits


def probar(motor, carpeta):
    filas = []
    for x in range(1,65):
        for j in range(1,9):
            z, pesos = ruta(x,j)
            w = pesos[-1]
            if 3**w > 2**j:
                for b in range(3):
                    filas.append((x,j,z,w,b))
    entrada = carpeta/"pruebas"
    with entrada.open("w") as f:
        for i,(x,j,z,w,b) in enumerate(filas,1):
            print("prueba",i,b,1,x,j,z,w,file=f)
    resultado=check_output([str(motor.resolve()),"1","3",str(entrada)],text=True)
    total, altos, maxh, ensayos = 0,0,0,0
    for (x,j,z,w,b),r in zip(filas,DictReader(StringIO(resultado)),strict=True):
        u = b+2
        for i in range(3):
            d = j+(3**u).bit_length()+i
            # La pendiente da para todo centro y < 2^d (Z+1) / 3^(W+u).
            superior = ((z+1)<<d)//3**(w+u)
            n = 0
            for y in range(1,superior+1,2):
                destino, pesos = ruta(y,d)
                h = pesos[-1]-w-u
                if h < 0 or not 1 <= 3**h*(z+1)-destino <= 1<<h:
                    continue
                if any((3**v<<d)<(3**u<<(j+k)) for k,v in enumerate(pesos)):
                    continue
                n+=1
                altos+=int(h>0)
                maxh=max(maxh,h)
            assert n==int(r["a"+str(i)])
            total+=n
            ensayos+=1
    print("Posiciones",len(filas),"relojes",ensayos,"centros",total,
          "en h positivo",altos,"h máximo",maxh)


if __name__=="__main__":
    op=ArgumentParser(description=__doc__)
    op.add_argument("--motor",type=Path,required=True)
    op.add_argument("--temporal",type=Path,required=True)
    if not __debug__:
        op.error("Se requieren comprobaciones activas")
    args=op.parse_args()
    with TemporaryDirectory(dir=args.temporal) as tmp:
        probar(args.motor,Path(tmp))
