"""Codex B. Contrastación de los 102000 saldos y los nuevos cruces por nivel."""
from csv import DictReader, writer
from decimal import Decimal, getcontext
from pathlib import Path
from sys import argv
getcontext().prec = 45


def cargar(p):
    with (Path(p)/'detalle').open() as f:
        return {(int(v['padre']), int(v['nivel'])):int(v['abiertas']) for v in DictReader(f)}


def texto(x, den):
    return f'{Decimal(10**9*x)/den:.12f}'


def contrastar():
    original, previo, actual, otro = map(cargar, argv[1:5])
    assert original.keys() == previo.keys() == actual.keys() == otro.keys() and len(otro) == 102000
    assert all(otro[r,b] == (original if r%65536 == 65535 else actual)[r,b] for r,b in actual)
    assert all((actual[k] == previo[k] if k[0]%65536 == 65535 else actual[k] < previo[k]) for k in actual)
    lineas = []
    resumen = []
    for b in range(15):
        den = 3**b << 373
        padres = sorted(r for r, i in original if i == b)
        total = sum(actual[r,b] for r in padres)
        maximo = max(actual[r,b] for r in padres)
        peor = min(r for r in padres if actual[r,b] == maximo)
        nuevos = [r for r in padres if actual[r,b]*10**7 < den <= previo[r,b]*10**7]
        for r in nuevos:
            lineas.append((r,b,previo[r,b],actual[r,b],den))
            print('Cruza',r,b,texto(previo[r,b],den),texto(actual[r,b],den))
        pendientes = [(actual[r,b],r) for r in padres if actual[r,b]*10**7 >= den]
        piso = (den-maximo)*10**14//den
        media = (den*6800-total)*10**14//(6800*den)
        superan = 6800-len(pendientes)
        resumen.append((b,peor,piso,media,superan,len(nuevos),min(pendientes)[1]))
        if b in (0,12,14):
            print('Nivel',b,'peor',peor,'piso y media en escala 10^12',piso,media,'superan',superan)
        if b == 14:
            cerca = sorted((v,r) for v,r in pendientes if v*10**9 < 120*den)
            print('Pendientes por debajo de 120 por mil millones', len(cerca))
            print('Cabeceras',sorted({r%65536 for v,r in cerca}))
            menor = min(pendientes)
            print('Más cercano',menor[1],texto(menor[0],den))
    for f, cabecera, valores in [
            ('cruces.csv','padre nivel antes despues denominador',lineas),
            ('medidas.csv','nivel peor cobertura_x10a12 media_x10a12 superan cruces siguiente',resumen),
            ('cercanos.csv','padre cabecera abiertas denominador',
             [(r,r%65536,v,den) for v,r in cerca])]:
        with (Path(argv[3])/f).open('w') as g:
            w = writer(g,lineterminator='\n')
            w.writerow(cabecera.split())
            w.writerows(valores)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Se requieren aserciones')
    contrastar()
