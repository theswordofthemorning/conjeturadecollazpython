"""Descartar el plazo anterior en cada clase física compatible con el no descenso."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from verificar_bloques import avanza, clasificar

M = 589824


def firme(n,h):
    x = n
    a = 1
    for j in range(1,h+1):
        if x%2:
            a *= 3
            x = 3*x+1
        x //= 2
        if a<1<<j:
            return False
    return True


def ejecutar(ruta,pendientes):
    filas = list(map(json.loads,(ruta/'enlace_previo_20261215.jsonl').read_text().splitlines()))
    assert [z[0] for z in filas]==sorted(json.loads(pendientes.read_text()))
    examinados = Counter()
    ultimos = []
    for r,H,n,m,J,X,B,t in filas:
        assert 16<H<=25 and 0<m<n and n%M==r and firme(n,H)
        assert n//(9<<H)==t
        x,w = avanza(n,H)
        y,v = avanza(m,J)
        assert X==x==y and v<=w+2 and B==2**J*3**(w+2-v)<=9<<H
        assert avanza(n+(9<<H),H)[0]==avanza(m+B,J)[0]
        if H==25:
            assert J==1 and 3*m+1==2*X
            ultimos.append(r)
        h = H-1
        for u in range(1<<(h-16)):
            z = r+M*u
            if firme(z,h):
                destino,peso = avanza(z,h)
                assert clasificar(z,h,destino,peso+2)==0
                examinados[h] += 1
    print('Subclases aún por encima y sin visitante ni siquiera en la cola',sorted(examinados.items()))
    print('Últimos padres, visita de un paso',ultimos)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    args = parser.parse_args()
    ejecutar(args.ruta,args.pendientes)
