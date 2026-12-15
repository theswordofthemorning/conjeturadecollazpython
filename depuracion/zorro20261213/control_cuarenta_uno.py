"""Cota inferior del tiempo hasta fusionarse al pasar por la marca de cuatro."""
from argparse import ArgumentParser
from pathlib import Path
from control_franjas import construir, hijos, tapado

INICIO = (0,11,500,761,0)


def salidas(tabla,z,c,l,r):
    for j,d,u,v,a in hijos(z,c,l,r):
        if not tapado(tabla,j,d,u,v):
            yield j,d,u,v


def datos():
    tabla = construir()
    niveles = [{INICIO[:2]:INICIO[2:4]}]
    cambios = [INICIO]
    for i in range(1,42):
        actual = niveles[-1]
        sig = actual.copy()
        for (z,c),b in actual.items():
            for j,d,u,v in salidas(tabla,z,c,*b):
                l,r = sig.get((j,d),(4251,0))
                sig[j,d] = min(l,u),max(r,v)
        assert ((1,0) in sig) == (i==41)
        if i < 41:
            cambios.extend((*k,*r,i) for k,r in sig.items() if actual.get(k) != r)
        niveles.append(sig)
    # Para las aristas sólo se necesitan las filas que sirven de testigo.
    filas = [INICIO]
    for z,c,l,r,i in filas:
        assert z<=4 and c>0
        if i==40:
            continue
        for j,d,u,v in salidas(tabla,z,c,l,r):
            posibles = [w for w in cambios if w[:2]==(j,d) and
                        w[2]<=u<=v<=w[3] and w[4]<=i+1]
            mejor = max(posibles,key=lambda w:w[4])
            if mejor not in filas:
                filas.append(mejor)
    print('Cambios de intervalo y filas alcanzadas',len(cambios),len(filas))
    print('Primer nivel con fusión posible',41,niveles[41][1,0])
    return filas


def fuente(filas):
    lineas = [
        '/- Generado por control_cuarenta_uno.py. Alturas en unidades de n/500. -/',
        'import UnaMarca', 'namespace Franjas.Demora',
        'structure Fila where', '  z : Nat', '  c : Nat',
        '  r : Banda', '  k : Nat', 'def franjas : List Fila := [']
    lineas.append(',\n'.join(f'  ⟨{z},{c},({l},{r}),{i}⟩' for z,c,l,r,i in filas)+']')
    return '\n'.join(lineas+['end Franjas.Demora',''])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    args = parser.parse_args()
    args.salida.write_text(fuente(datos()),encoding='utf-8')
