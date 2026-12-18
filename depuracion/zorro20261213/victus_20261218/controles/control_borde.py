"""Relaciona los residuos formales de Borde.lean con las dos tablas del piloto."""
import argparse
import csv
import re
import sys
from pathlib import Path


def verificar(raiz,archivo):
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    import piloto
    from indice import caida, filtro
    binario = 2**8178
    ternario = 3**14
    base = ((2**8176-191362)*pow(531441,-1,binario))%binario
    t0 = base + binario*((414-base)*pow(binario,-1,ternario)%ternario)
    literal = re.search(r'def t0 : Nat := (0x[0-9a-f]+)',archivo.read_text()).group(1)
    assert int(literal,16) == t0
    tabla = piloto.ternario()
    perfil = (raiz/'datos/perfil_30.txt').read_text().strip()
    with (raiz/'datos/ramas_ipp.csv').open() as f:
        clases = {int(l['t_mod_131072']) for l in csv.DictReader(f)}
    assert not tabla[414]
    assert perfil[12894] == '<'
    assert 127582 not in clases
    for v in (0,1,7,12345):
        t = t0+binario*ternario*v
        n = 212383+589824*t
        q = 191362+531441*t
        assert t%ternario == 414 and t%2**14 == 12894 and t%2**17 == 127582
        assert q%binario == 2**8176 and q%131072 == 0
        assert (q//binario) == 2242276023993+531441*ternario*v
        assert caida(212383,t,8192) is None and filtro(212383,t) == 8176
        y,w = piloto.atajo(n,30)
        assert y%3==2 and w==25
        z,w = piloto.atajo(y,8162)
        assert w == 8162 and z%4==2
        # El par de tipo 2 va seguido de impar. En el piloto se elige el derecho.
        a,b,c = (piloto.atajo(x,8164)[0] for x in (y//3,y,3*y+2))
        assert a!=b and b==c
        print('v',v,'peso desde 16',8176,'lado derecho, sin descenso hasta 8192')
    print('El índice inicial coincide con Borde.lean y mide',t0.bit_length(),'bits.')
    print('Perfil en 30 sólo izquierdo. Resto ternario 414 sin certificado en el piloto.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O')
    p = argparse.ArgumentParser()
    p.add_argument('--paquete',type=Path,required=True)
    p.add_argument('--lean',type=Path,required=True)
    args = p.parse_args()
    verificar(args.paquete,args.lean)
