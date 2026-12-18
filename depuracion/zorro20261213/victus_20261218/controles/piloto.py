"""Reconstrucción del piloto de 212383. Sin dependencias. No modifica el laboratorio."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
from descensos import atajo, limites, RUTA, PASO

R = 212383
B = 2**14
K = 3**14
N0 = R+PASO*414


def comprueba(y, e, a, d, x, paso, j):
    assert 0 < x < R+PASO*a and 0 < paso <= PASO*d
    for _ in range(j):
        assert paso % 2 == 0
        paso = paso*(3 if x & 1 else 1)//2
        x = (3*x+1)//2 if x & 1 else x//2
    assert (x, paso) == (y, 3**e)


def ternario():
    # En la pila t=a+3^d k. Cada nodo inverso tiene x+2^j 3^v k.
    tabla = bytearray(K)
    for y, e in [(574085, 13), (3*574085+2, 14)]:
        pila = [(y, e, 0, 0, 0)]
        while pila:
            x, v, j, d, a = pila.pop()
            paso = (1 << j)*3**v
            if paso <= PASO*3**d and x < R+PASO*a:
                # Desde t=a+3^d k la llegada es y+3^e*a+3^(e+d) k.
                comprueba(y+3**e*a, e+d, a, 3**d, x, paso, j)
                tabla[a::3**d] = bytes([1])*3**(14-d)
                continue
            # j+v+14-d no decrece. Una pendiente admisible exige <=41.
            coste = j+v+14-d
            if coste > 41:
                continue
            if coste < 41:
                pila.append((2*x, v, j+1, d, a))
            if v:
                if x % 3 == 2:
                    pila.append(((2*x-1)//3, v-1, j+1, d, a))
            elif d < 14:
                b = (2-x)*(-1 if j % 2 else 1) % 3
                pila.append(((2*(x+b*paso)-1)//3, 0, j+1, d+1, a+b*3**d))
    assert sum(tabla) == 979977+11395
    assert not tabla[414] and not tabla[115102]
    assert 191361 < R and 3**12 < PASO  # la izquierda en 16 ya es menor
    return tabla


def buscar(y, e, a):
    n = R+PASO*a
    pila = [(y, e, 0)]
    while pila:
        x, v, j = pila.pop()
        if j+v > 33:
            continue
        p = 2**j*3**v
        if x < n and p <= PASO*B:
            comprueba(y, e, a, B, x, p, j)
            return True
        if v and x % 3:
            # Invertir d-1 pasos pares y un impar. Se preserva j+v <= 33.
            for d in range(1 if x % 3 == 2 else 2, 35-j-v, 2):
                pila.append((((x << d)-1)//3, v-1, j+d))
    return False


def clase(a):
    n = R+PASO*a
    y, w = atajo(n, 30)
    assert y % 3
    if buscar(y, w+2, a):
        return '.', w, y
    izq = buscar(y//3, w+1, a)
    der = buscar(3*y+y % 3, w+3, a)
    return ('=' if izq and der else '<' if izq else '>' if der else '-'), w, y


def marcha(estados, h, nuevos, umbrales):
    # estado libre o falta que la terna elija el lado b tras cero o un par.
    # La primera P lleva la terna C2 a C1. En C1 la letra de entrada decide.
    salida = {}
    for j in range(30, h+1):
        if j in nuevos:
            salida[j] = sum(v*(2 if b == -1 else 1) for (w, c, b), v in estados.items())
        if j == h:
            break
        sig = Counter()
        for (w, c, b), cantidad in estados.items():
            for bit in (0, 1):
                if w+bit < umbrales[j+1]:
                    continue
                if b == -1 or c == 1 and bit == b:
                    sig[w+bit, 0, -1] += cantidad
                elif c == 2:
                    sig[w+bit, 1+bit, b] += cantidad
        estados = sig
    return salida


def piloto():
    tabla = ternario()
    u = K-sum(tabla)
    perfil = []
    hist = Counter()
    estados = Counter()
    ramas = []
    for a in range(B):
        signo, w, y = clase(a)
        perfil.append(signo)
        hist[signo] += 1
        if signo in '.=':
            continue
        q = (191362+3**12*a) % B
        c = y % 3
        b = {'-': -1, '<': 1, '>': 0}[signo]
        estados[w, c if b >= 0 else 0, b] += 1
        # Y = 8k+5 => I P P. En C1 elige derecha, en C2 izquierda.
        gana = w == 20 and (signo == '-' or (signo, c) in [('<', 1), ('>', 2)])
        if gana:
            z = (5-y)*pow(3**22, -1, 8) % 8
            t = a+B*z
            n = R+PASO*t
            m = (y+3**22*z-1)//4
            assert 0 < m < n and 2*3**22 < PASO*8*B
            assert n == R+PASO*t and atajo(n, 33) == (atajo(m, 1)[0], 21)
            assert all(3**atajo(n, j)[1] >= 1 << j for j in range(34))
            ramas.append((a, q, signo, c, z, t, n, m))
    assert hist == {'.': 14744, '=': 27, '<': 420, '>': 10, '-': 1183}
    assert len(ramas) == 467 and (414, 6976, '-', 2, 7, 115102, 67890134431, 55115265241) in ramas
    print('Perfil en 30', sorted(hist.items()))
    print('Ternarios ya cubiertos y restantes', sum(tabla), u)
    print('Clases IPP netas a partir de 30', len(ramas))
    csv = 'a_mod_16384,q_mod_16384,estado_30,c_30,z_mod_8,t_mod_131072,n0,m0\n'
    csv += ''.join(','.join(map(str, fila))+'\n' for fila in ramas)
    cortes = (30, 33, 64, 128, 192, 256, 386, 565, 640)
    quedan = marcha(estados, max(cortes), cortes, limites(max(cortes))[0])
    resto = {h: Fraction(v*u, 2*K*2**(h-16)) for h, v in quedan.items()}
    assert resto[30] == Fraction(10601305212, 2*6**14)
    extra = Fraction(len(ramas)*u, 8*B*K)
    print('Densidad añadida sólo por IPP', extra, float(100*extra), 'puntos')
    print('Cobertura con sólo IPP sobre el piloto', float(100*(1-resto[30]+extra)), '%')
    print('H  fracción restante piloto más caída  fracción restante del hueco de 30')
    for h in cortes:
        print(h, f'{float(resto[h]):.12g}', f'{float(resto[h]/resto[30]):.12g}')
    # La suma de ambos controles requiere revisar si IPP tuvo alguna caída hasta 33.
    assert all(3**atajo(f[6], 33)[1] > 1 << 33 for f in ramas)
    print('Cobertura a 33 con piloto, caída e IPP sin solapes', float(100*(1-resto[33]+extra)), '%')
    return {'ramas_ipp.csv': csv,
            'perfil_30.txt': ''.join(perfil)+'\n',
            'cruce.csv': 'H,numerador_pendiente,denominador\n'+''.join(
                f'{h},{resto[h].numerator},{resto[h].denominator}\n' for h in cortes)}


def transferencias():
    filas = ['padre,q0,t_121664_mod_131072']
    for linea in (RUTA / 'padres_tres_20261215.txt').read_text().splitlines():
        r = int(linea.split()[0])
        x, w = atajo(r,16)
        if w==11 and x%3==2:
            q = (x+1)//3
            t = ((121664-q)*95505)%131072
            assert (q+3**12*t)%131072==121664
            filas.append(f'{r},{q},{t}')
    assert len(filas)==1571
    return '\n'.join(filas)+'\n'


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    tablas = piloto()
    tablas['transferencia.csv'] = transferencias()
    referencia = Path(__file__).resolve().parents[1]/'evidencia/tablas.sha256'
    huellas = {nombre:h for h,nombre in map(str.split,referencia.read_text().splitlines())}
    assert set(tablas)==set(huellas)-{'descensos.csv'}
    for nombre, contenido in tablas.items():
        datos = contenido.encode('utf-8')
        assert sha256(datos).hexdigest()==huellas[nombre], nombre
        (args.salida / nombre).write_bytes(datos)
    print('Verificado.')
