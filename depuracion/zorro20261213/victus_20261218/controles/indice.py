"""Certificados individuales para un padre. Parámetro t en decimal o prefijo 0x."""
import argparse
from pathlib import Path
import csv
from math import comb
from decimal import Decimal, localcontext
from descensos import atajo, PASO, RUTA

H, K = 8176, 5153
U = 1 << H
PADRES = {int(l.split()[0]) for l in (RUTA/'padres_tres_20261215.txt').read_text().splitlines()}


def resumen(n):
    if n.bit_length() < 321:
        return str(n)
    return f'entero de {n.bit_length()} bits, últimos 16 hexadecimales {n % 2**64:016x}'


def datos(r):
    x, w = atajo(r, 16)
    return x, 3**(w+2)


def filtro(r, t):
    x, a = datos(r)
    _, w = atajo(x+a*(t % U), H)
    return w


def extremos(r):
    x, a = datos(r)
    t = (-(x+1)*pow(a, -1, U)) % U
    assert (x+a*t+1) % U == 0 and filtro(r, t) == H
    return t


def caida(r, t, limite):
    n = r+PASO*t
    z = n
    for j in range(1, limite+1):
        z = (3*z+1)//2 if z & 1 else z//2
        if z < n:
            periodo = 1 << max(0,j-16)
            t0 = t % periodo
            n0 = r+PASO*t0
            m0, w = atajo(n0,j)
            inc = (PASO*periodo >> j) * 3**w
            assert 0 < inc < PASO*periodo
            assert z == m0+inc*(t//periodo)
            return j, z, t0, periodo, m0, inc
    return None


def preguntar(r,t,limite,ramas):
    w = filtro(r,t)
    n = r+PASO*t
    print('r', r, 't', resumen(t), 'n', resumen(n))
    print('Peso después del paso 16 en la criba de Lean', w, 'de', H)
    print('En la criba' if w >= K else 'Fuera de la criba. Lean garantiza caída en hasta 8192 pasos T.')
    if r == 212383:
        with ramas.open() as f:
            for fila in csv.DictReader(f):
                if int(fila['t_mod_131072']) == t % 131072:
                    v = t//131072
                    m = int(fila['m0'])+62762119218*v
                    assert 0 < m < n and atajo(m, 1)[0] == atajo(n, 33)[0]
                    print('Testigo IPP. T^33(n)=T(m) con m =', fila['m0'], '+ 62762119218·v y v =', resumen(v))
                    print('Resto de m', m % PASO, 'en la lista pendiente', m % PASO in PADRES)
                    break
    d = caida(r,t,limite)
    if d is None:
        assert limite < 8192 or w >= K
        print('Sin caída propia en el plazo', limite, 'de T. No decide las otras vías de reunión.')
        return
    j, m, a, periodo, m0, inc = d
    print('Primer descenso en T',j,'destino',resumen(m),'resto de m',m % PASO,
          'en la lista pendiente', m % PASO in PADRES)
    if m0 < r+PASO*a:
        print('Para todo v≥0 con t =',resumen(a),'+ 2^'+str(periodo.bit_length()-1)+'·v')
        print(f'T^{j}(n) =',resumen(m0),'+',resumen(inc),'·v < n')
    else:
        print('Sólo se afirma el resultado para el t suministrado.')


def control(ramas):
    assert 12289**5168 < 2**8192*4096**5168
    assert 10**121*8**H < 2**H * 5**K * 3**(H-K)
    coef = comb(H,K)
    total = coef
    for j in range(K,H):
        coef = coef*(H-j)//(j+1)
        total += coef
    assert coef == 1 and total*10**123 < U
    with localcontext() as ctx:
        ctx.prec = 16
        print('Fracción retenida por la criba binomial', Decimal(total)/U)
        print('Fracción de todos los naturales retenida al cruzar los 6800',
              Decimal(total)*6800/(U*PASO))
    for r in (27, 212383, 325567, 589807):
        assert r in PADRES
        t = extremos(r)
        assert caida(r,t,8192) is None
        assert caida(r,0,167) is not None
        assert filtro(r,t+U) == H
        print(r, 'racha de 8176 impares tras el paso 16', resumen(t))
    preguntar(212383,115102,8192,ramas)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--padre',type=int,default=212383)
    parser.add_argument('--t',type=lambda s:int(s,16) if s.startswith('0x') else int(s))
    parser.add_argument('--limite',type=int,default=8192)
    parser.add_argument('--racha',action='store_true',help='Genera t con 8176 impares desde el corte 16.')
    parser.add_argument('--control',action='store_true')
    parser.add_argument('--ramas',type=Path,required=True)
    args=parser.parse_args()
    if args.padre not in PADRES or args.limite<0:
        parser.error('Se requiere un padre de la lista y un límite no negativo.')
    if args.control:
        control(args.ramas)
    else:
        t = extremos(args.padre) if args.racha else args.t
        if t is None or t < 0:
            parser.error('Indique --t con un entero no negativo o bien --racha.')
        preguntar(args.padre,t,args.limite,args.ramas)
