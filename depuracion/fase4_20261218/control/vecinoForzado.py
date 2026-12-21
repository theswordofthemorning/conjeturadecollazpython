"""Elegir una continuación del origen dentro de su propia progresión.

El bit que se prescribe es siempre el del sitio con menor peso hasta
ese momento. Se reconstruye al final el parámetro que lo realiza.
"""
from argparse import ArgumentParser
from csv import DictReader, writer
from pathlib import Path


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def destino(x, n):
    peso = 0
    for i in range(n):
        peso += x % 2
        x = paso(x)
    return x, peso


def cambio(k, d, i):
    b = (i+d) % 2
    h = k+b-i
    if h < 0:
        return 1, (1-3*d)//2, b, True
    return h, (3**b*d+b-3**h*i)//2, b, False


def longitud(d):
    v = abs(d)**5
    n = 0
    while 32**n < 3**n*v:
        n += 1
    return n


def salto(n):
    assert n != 0
    return (n & -n).bit_length()-1


class Regla:
    def __init__(self, quinto, final):
        self.quinto = quinto.read_bytes()
        self.final = final.read_bytes()
        assert len(self.quinto) == 7*2**17 and len(self.final) == 7*2**19

    def valor(self, k, d):
        return self.quinto[k*2**17+d % 2**17]

    def remate(self, k, d):
        if 0 <= k <= 6 and -2**18 <= d < 2**18:
            return self.final[k*2**19+d+2**18]
        return 255

    def palabra(self, k, d, intercambio=False):
        datos = []
        inicio, origen = k, d

        def avanzar(i):
            nonlocal k, d, intercambio
            k, d, b, invierte = cambio(k, d, i)
            datos.append(b if intercambio else i)
            intercambio ^= invierte

        while k:
            s = salto(3**k-1)
            if d % 2 == 0:
                if d % (2**(s+1)) == 0:
                    avanzar(1)
                while d % 2 == 0:
                    avanzar(0)
            avanzar(1)
        m = inicio//2
        assert len(datos) <= 2*inicio+3*m-m.bit_count()
        assert (abs(d)+1)*4**inicio <= (abs(origen)+3**inicio)*3**inicio
        limite = len(datos)+longitud(d)+10
        for _ in range(max(0, longitud(d)-13)):
            if self.remate(k, d) <= min(23, limite-len(datos)):
                break
            for i in (0, 1):
                h, e, b, _ = cambio(k, d, i)
                if h <= 6 and self.valor(h, e)+5*(i+b) <= self.valor(k, d)+2:
                    avanzar(i)
                    break
            else:
                raise AssertionError('No hay transición favorable')
        faltan = self.remate(k, d)
        assert faltan <= 23 and faltan+len(datos) <= limite
        for j in range(faltan, 0, -1):
            for i in (0, 1):
                h, e, _, _ = cambio(k, d, i)
                if self.remate(h, e) == j-1:
                    avanzar(i)
                    break
            else:
                raise AssertionError('No hay paso final')
        assert k == d == 0
        return datos


def origen_pedido(datos):
    # Cada impar central se invierte por (2z-1)/3 en el anillo binario.
    m = 2**len(datos)
    inv = pow(3, -1, m)
    x = 0
    for i in reversed(datos):
        x = ((2*x-1)*inv if i else 2*x) % m
    return x


def forzar(regla, r, t, bits, tritos):
    x = r+589824*t
    assert x > 1 and t >= 0 and bits >= 0
    j = 16+bits
    u, a = destino(x, j)
    v, b = destino(x-1, j)
    k = abs(a-b)
    d = v-3**k*u if a <= b else u-3**k*v
    datos = regla.palabra(k, d, a > b)
    n = len(datos)
    objetivo = origen_pedido(datos)
    marcas = []
    for z in tritos:
        assert z >= 0
        q = (objetivo-u)*pow(3**(a+2+z), -1, 2**n) % 2**n
        y = x+2**j*3**(z+2)*q
        assert destino(y, j+n) == destino(y-1, j+n)
        marcas.append(q)
    return k, d, n, marcas


def tabla(ruta):
    with ruta.open(encoding='utf-8') as f:
        return [{k: int(v) for k, v in a.items()} for a in DictReader(f)]


def censo(args, regla):
    avisos = {v['binario']: v for v in tabla(args.evidencia/'avisos.csv')}
    semillas = tabla(args.evidencia/'sociosMinimos.csv')
    filas = []
    for a in tabla(args.evidencia/'visitas49.csv'):
        r, t = a['padre'], a['t']
        x = r+589824*t
        activo = avisos[r % 65536]['modo']
        descarta = False
        if activo:
            u = destino(x, 16)[0]
            espera = 0 if activo == 3 else salto(u+1)+1
            assert espera < 373
            descarta = not destino(u, espera)[0] % 2
        previas = []
        for z in (0, 14):
            antes = a['antes'+str(z)] or descarta
            antes = antes or any(v['tritos'] <= z and
                                (x-v['origen']) % v['paso_origen'] == 0 for v in semillas)
            assert antes or not a['nueva'+str(z)]
            previas.append(int(antes))
        k, d, n, marcas = forzar(regla, r, t, 373, (0, 14))
        filas.append([r, t, *previas, k, d, n, *marcas])
    assert len(filas) == 6800
    with args.salida.open('w', encoding='utf-8', newline='') as f:
        salida = writer(f, lineterminator='\n')
        salida.writerow('padre t cubierto0 cubierto14 k d pasos q0 q14'.split())
        salida.writerows(filas)
    for i, z in enumerate((0, 14)):
        vivos = [a for a in filas if not a[2+i]]
        print('Nivel, pendientes antes de elegir bits, mínimo y máximo adicional',
              z, len(vivos), min(a[6] for a in vivos), max(a[6] for a in vivos))
        print('Con q igual a cero', sum(not a[7+i] for a in vivos))
        print('Mayor número de bits, padre y t', max((a[6], a[0], a[1]) for a in vivos))
    print('Máximos globales de nivel y de pasos', max(a[4] for a in filas), max(a[6] for a in filas))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--quinto', type=Path, required=True)
    p.add_argument('--final', type=Path, required=True)
    modos = p.add_subparsers(dest='modo', required=True)
    uno = modos.add_parser('casilla')
    for campo in ('r', 't', 'bits', 'tritos'):
        uno.add_argument('--'+campo, type=int, required=True)
    todos = modos.add_parser('censo')
    todos.add_argument('--evidencia', type=Path, required=True)
    todos.add_argument('--salida', type=Path, required=True)
    args = p.parse_args()
    regla = Regla(args.quinto, args.final)
    if args.modo == 'censo':
        censo(args, regla)
    else:
        k, d, n, (q,) = forzar(regla, args.r, args.t, args.bits, [args.tritos])
        print('Estado', k, d)
        print('t =', args.t, '+ 2^', args.bits, '* 3^', args.tritos, '* (', q, '+ 2^', n, '* l )')
        print('Fecha de encuentro equilibrado', 16+args.bits+n)
