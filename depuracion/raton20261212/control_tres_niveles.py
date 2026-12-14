"""Atajo T sobre positivos. Certificados enteros para interpolar el peso s(j,n)."""
from argparse import ArgumentParser


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def previos(x):
    yield 2*x
    if (2*x) % 9 in (4, 7):
        yield (2*x-1)//3


def potencial(modulo, rondas):
    """La entrada de x ve su clase módulo 3M. El coste sólo ve su clase módulo M."""
    valores = [0]*modulo
    for ronda in range(1, rondas+1):
        nuevos = valores.copy()
        for x in range(1, 3*modulo):
            if x % 3:
                exigencia = min(2-5*(y % 2)+valores[y % modulo] for y in previos(x))
                nuevos[x % modulo] = max(nuevos[x % modulo], exigencia)
        if nuevos == valores:
            return ronda, valores
        valores = nuevos
    raise ArithmeticError('Sin estabilización en el plazo indicado')


def comprobar_tabla(valores):
    m = len(valores)
    for x in range(1, 3*m):
        if x % 3:
            ok = False
            for y in previos(x):
                assert y > 0 and y % 3 and paso(y) == x
                if 2+valores[y % m] <= 5*(y % 2)+valores[x % m]:
                    ok = True
            assert ok


def fila_lean(valores):
    partes = [', '.join(map(str, valores[i:i+18])) for i in range(0, len(valores), 18)]
    return '  ['+',\n   '.join(partes)+']'


def peso(j, x):
    q = 0
    for _ in range(j):
        q += x % 2
        x = paso(x)
    return q


def interpolar(p, x, j, q, d, w):
    y, a, restante = x, 0, w
    while peso(j, y) != q:
        assert a < d
        if restante:
            y = next(z for z in previos(y) if 2+p[z % 243] <= 5*(z % 2)+p[y % 243])
        else:
            y *= 2
        restante -= y % 2
        a += 1
        assert y % 3 and 5*restante+p[y % 243] <= 2*(d-a)+13
        assert peso(j, y) >= q and peso(j-d+a, y)+restante <= q
    assert y * 3**w <= 27*(1 << d)*x
    z = y
    for _ in range(a):
        z = paso(z)
    assert z == x
    return a, y


def cotejo(p, hasta, plazos):
    casos, nulos, maximo = 0, 0, (0,)
    for x in range(1, hasta+1):
        if x % 3 == 0:
            continue
        for j in plazos:
            superior = peso(j, x)
            for d in range(j+1):
                inferior = peso(j-d, x)
                for w in {0, 2*d//5}:
                    for q in range(inferior+w, superior+1):
                        a, y = interpolar(p, x, j, q, d, w)
                        casos += 1
                        nulos += a == 0
                        maximo = max(maximo, (a, x, j, q, d, w, y))
    print(f'Hasta {hasta}, plazos {plazos}, consultas {casos}, sin retroceso {nulos}')
    print(f'Máximo (a,x,j,q,D,W,y)={maximo}')


def main():
    opciones = ArgumentParser(description=__doc__)
    opciones.add_argument('--rondas', type=int, required=True)
    opciones.add_argument('--tabla', action='store_true')
    opciones.add_argument('--hasta', type=int)
    opciones.add_argument('--plazos', type=int, nargs='+')
    args = opciones.parse_args()
    ronda, p = potencial(243, args.rondas)
    comprobar_tabla(p)
    if args.tabla:
        print(fila_lean(p))
        return
    if not args.hasta or not args.plazos or min(args.plazos) < 0:
        opciones.error('Indicar --hasta y --plazos para el control')
    print(f'Módulo {len(p)}, primera ronda sin cambios {ronda}, máximo {max(p)}, suma {sum(p)}')
    cotejo(p, args.hasta, args.plazos)
    for u, q, d, w in [(654, 412, 85, 34), (569, 378, 120, 48), (449, 330, 200, 80)]:
        izq = (1 << u)*q**q*(u-q)**(u-q)*3**w
        der = (1 << d)*u**u
        assert 2*der <= izq < 4*der and 5*w <= 2*d
        print(f'j={u}, q={q}, D={d}, W={w}, quedan j={u-d}, q={q-w}, margen entero 1 bit')


if __name__ == '__main__':
    main()
