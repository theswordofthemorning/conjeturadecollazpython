"""Segunda comprobación en sentido directo. Usa marcha, del piloto del ZIP ya auditado."""
import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys


def verificar(raiz,registro):
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    import piloto
    h = 8192
    ternarios = 3**14
    u = ternarios-sum(piloto.ternario())
    lim = piloto.limites(h)[0]
    estados = Counter()
    for a,l in enumerate((raiz/'datos/perfil_30.txt').read_text().strip()):
        if l in '.=':
            continue
        y, w = piloto.atajo(212383+589824*a,30)
        c, b = (0,-1) if l=='-' else (y%3,int(l=='<'))
        estados[w,c,b] += 1
    # Avanza por los dos bits posibles. En los indecisos el último lado pesa 1/2.
    pendiente = piloto.marcha(estados,h,{h},lim)[h]
    brecha = Fraction(pendiente*u,2*ternarios*2**(h-16))
    vivas,p,e,r = [Fraction(*map(int,linea.split())) for linea in registro.read_text().splitlines()]
    assert brecha == p
    print('El cruce a 8192 coincide exactamente con marcha del ZIP.',flush=True)
    # En cada una de las 467 clases el peso total en 33 es 21.
    # Se mantiene una fila que cuenta la continuación en orden directo.
    peso = 21
    fila = [1]
    for j in range(34,h+1):
        nueva = [fila[0]]+[a+b for a,b in zip(fila,fila[1:])]+[fila[-1]]
        if 3**peso < 2**j:
            nueva = nueva[1:]
            peso += 1
        fila = nueva
    volumen = Fraction(sum(fila)*467*u,ternarios*2**(h-16))
    assert volumen == e and 0 < brecha-volumen == r < vivas
    print('La ganancia IPP y la fracción restante coinciden como racionales.',flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O')
    p = argparse.ArgumentParser()
    p.add_argument('--paquete',type=Path,required=True)
    p.add_argument('--registro',type=Path,required=True)
    args = p.parse_args()
    verificar(args.paquete,args.registro)
