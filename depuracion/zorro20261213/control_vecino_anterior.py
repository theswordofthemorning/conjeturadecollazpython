"""Primer corte posible de la visita a X−1 con separación de dos impares."""
from argparse import ArgumentParser
from collections import Counter, deque
import json
from pathlib import Path

from control_bloques import visita
from control_pares_separados import alzar, padres
from control_rama_impar import inversas


def retroceder(largo):
    # Y+1 = 2^k (X+1) − d, con d entero de cualquier signo.
    limite = 6+largo//3
    cola = deque((k, (4*2**k-2)//3, 'I') for k in range(1,limite+1,2))
    vistos = set(cola)
    while cola:
        k,d,palabra = cola.popleft()
        if len(palabra) == largo:
            continue
        for t in (0,1):
            if t and (len(palabra)+2 > largo or palabra.startswith('IP')):
                continue
            for b in range(limite-k+t+1):
                j = k+b-t
                z = 2**b*(d+1)-1-(2**t-1)*2**j
                if z%3:
                    continue
                assert j >= 1
                hijo = j,2*(z//3),'I'+'P'*t+palabra
                if hijo not in vistos:
                    vistos.add(hijo)
                    cola.append(hijo)
    return vistos


def revisar(largo, salida):
    estados = retroceder(largo)
    compatibles = {}
    for k,d,palabra in estados:
        if k <= 6:
            compatibles.setdefault((k,d),set()).add(palabra)
    print('Estados, pares terminales',len(estados),len(compatibles))
    iniciales = padres()
    resultados = []
    for (k,d),palabras in sorted(compatibles.items()):
        for r,x,w in iniciales:
            y = 2**k*(x+1)-d-1
            assert y > 0
            for m,j,B in inversas(y,w+2,16-k):
                assert m < r
                for palabra in sorted(palabras):
                    n,z,u = alzar(r,x,w,palabra)
                    a = visita(n,16+len(palabra),z-1,u+2)
                    assert a and a[0] == m+(B << k)*((n-r)//589824)
                    resultados.append([palabra,k,d,r,x,m,j,B,n,z,u,*a])
    print('Candidatos, palabra y par terminal',len(resultados),Counter((w,k,d) for w,k,d,*_ in resultados))
    print('Padres',sorted({fila[3] for fila in resultados}))
    (salida/'visitas_menos_uno_20261215.jsonl').write_text(
        ''.join(json.dumps(fila,separators=(',',':'))+'\n' for fila in resultados))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--largo',type=int,required=True)
    args = parser.parse_args()
    assert args.largo == 16
    revisar(args.largo,args.salida)
