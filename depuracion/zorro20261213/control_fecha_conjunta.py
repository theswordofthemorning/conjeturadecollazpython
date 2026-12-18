"""Prescribir la primera entrada y una demora larga del código en el mismo índice."""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random

from control_aislamiento_quinto import exponente
from control_fecha_red import clase, verificar, DERECHA
from control_regreso_total import exigir, paso
from control_seis_quintos import mirar, posicion, verificar_palabra, ventanas


def ensayo(h, fecha, c, extremo, semilla, intentos, archivo):
    R = fecha-3
    M = 3**exponente(fecha-1)
    t = (M-1).bit_length()
    C = h//5+c+t
    b = (C+999)//1000
    L = C+b
    l = L-28
    J = (171*L+49)//50
    k = J+l
    P = h-t-R-21-k
    exigir(P>0 and b>=4 and l>=3000 and R>=175, (h, fecha, P))
    bajo = 2**(h+1)-M*2**(h-t)
    inicial, periodo = clase(fecha)
    p = bajo+(inicial-bajo)%periodo
    Z = verificar(p, fecha, False)
    d = M*3**(R+11)
    incremento = (-(Z+1)*pow(d, -1, 2**P)) % 2**P
    p += incremento*periodo
    periodo *= 2**P
    Z = verificar(p, fecha, False)
    exigir((Z+1)%2**P == 0 and bajo<=p<bajo+periodo, fecha)
    base = 3**P*((Z+1)//2**P)-1
    d *= 3**P
    W = l//2
    j = posicion(L, J, W, k, R+P+6, extremo, M)
    z = J-j
    giro = pow(3, J+W)
    inverso = pow(giro*d, -1, 2**k)
    generador = Random(semilla)
    primero = (3**j-2**j)*3**(W+z)+2**(j+l)*(3**z-2**z)
    for intento in range(1, intentos+1):
        centro = [0, 1]
        for _ in range((l-6)//2):
            q = generador.getrandbits(1)
            centro.extend([q, 1-q])
        centro += [0]*(l%2)+[1, 1, 0, 0]
        datos = verificar_palabra(centro, True)
        if datos is None:
            continue
        w, A = datos
        exigir(w==W, w)
        suma = primero+2**j*3**z*A
        a = (-(giro*base+suma)*inverso)%2**k
        X, resto = divmod(giro*(base+d*a)+suma, 2**k)
        exigir(resto==0, intento)
        cola = []
        y = X % 2**L
        for _ in range(L):
            cola.append(y % 2)
            y = paso(y)
        extra = next((i for i in range(0,b-3,4) if cola[C+i:C+i+4] == [1,1,0,1]), None)
        if extra is None or not ventanas(cola, l//100, True):
            continue
        valor = p+periodo*a
        exigir(bajo<=valor<2**(h+1), intento)
        verificar(valor, fecha)
        bits = list(map(int,DERECHA[2:]))+[1]*(P+j)+centro+[1]*z
        n, margen = mirar(valor, R, bits, h+h//5+c, b, extra)
        print(h, c, j, z, extra, hex(valor), file=archivo, flush=True)
        print('fecha', h, fecha, c, t, P, l, j, z, intento, extra, n, margen,
              sha256(hex(valor).encode()).hexdigest(), flush=True)
        return
    raise ArithmeticError((h, fecha, intentos))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--caso', type=int, nargs=3, action='append', required=True,
                        metavar=('ALTURA','FECHA','EXTREMO'))
    parser.add_argument('--adicional', type=int, required=True)
    parser.add_argument('--semilla', type=int, required=True)
    parser.add_argument('--intentos', type=int, required=True)
    parser.add_argument('--origenes', type=Path, required=True)
    args = parser.parse_args()
    exigir(args.adicional >= 0 and args.intentos>0, args)
    with args.origenes.open('w') as archivo:
        for h, fecha, extremo in args.caso:
            exigir(extremo in (0,1), extremo)
            ensayo(h, fecha, args.adicional, extremo, args.semilla, args.intentos, archivo)
