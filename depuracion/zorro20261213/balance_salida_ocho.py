"""Cruce exacto con F y las dos reglas de Quince Menos en cortes 16 a 19."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path

from control_cortes import corte, menor, pruebas
from control_salida_ocho import escribir


def balance(ruta):
    testigos = [json.loads(l) for l in (ruta/'vecinos_20261215.jsonl').read_text().splitlines()]
    hist = json.loads((ruta/'cruces_salida_20261215.json').read_text())['parejas']
    padres = sorted({l[0]%65536 for l in testigos})
    assert len(padres)==1360
    total = len(testigos)<<28
    # El primer vecino accesible que se reúne exige s≥k y tiene peso 2^-k.
    nueva = sum(c<<(8-((v&w)&-(v&w)).bit_length())
                for r,*lista in testigos
                for v in [sum(1<<i for i,z in enumerate(lista) if z)]
                for w,c in hist if v&w)
    print('Total, regla nueva',total,nueva)
    print('h, anteriores con s=0 y s=1, solape, ganancia, unión en padres y total en positivos')
    with (ruta/'balance_salida_20261215.jsonl').open('w',encoding='utf-8') as f:
        for h in range(16,20):
            origenes = set()
            por_s = [0,0]
            for r in padres:
                for n in range(r,1<<h,65536):
                    y,p = corte(n,h)
                    if not any(pruebas(n,h,y,p,lambda z,e: menor(z,e,h))):
                        continue
                    origenes.add(n)
                    x = corte(n,16)[0]+1
                    s = (x&-x).bit_length()-1
                    assert s == 0 or (s==1 and h==19)
                    por_s[s] += 1
            # En s=1 sólo sirve k=1. A 19 bits W está fijado módulo 4.
            comun = 0
            if h==19:
                for r,v,*_ in testigos:
                    if not v:
                        continue
                    x,p = corte(r,16)
                    # Para W=1 mod 4 la reunión con k=1 se da a dos pasos.
                    for b,frec in ((1,1<<19),(3,sum(c for w,c in hist if w&1)-(1<<19))):
                        d = (2*b*3-x-1)*pow(3**(p+2),-1,8)%8
                        if (r+589824*d)%2**19 in origenes:
                            comun += frec<<6
            anterior = len(origenes)*5<<(28-(h-16))
            union = Fraction(anterior+nueva-comun,total)
            alcance = 1-(1-union)*Fraction(len(testigos),589824)
            print(h,*por_s,comun,nueva-comun,union,float(union),alcance,float(alcance))
            escribir(f,dict(serie='cruce_salida',fecha='2026-12-15',indice=21,
                             plazo=h,total=total,formula=anterior,copa=nueva,ambas=comun))


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio', type=Path,required=True)
    balance(parser.parse_args().directorio)
