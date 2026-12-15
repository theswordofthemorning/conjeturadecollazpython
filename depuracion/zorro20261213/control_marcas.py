"""Primera pérdida de dos marcas y densidad mínima con pesos por marca."""
from argparse import ArgumentParser
from fractions import Fraction

from control_ruptura import unidad, vuelta
from control_orden import paso, valoracion


# L, resto, salida, pendiente entera de la salida, corte de s, marca, exponente.
FILAS = ((6, 56, 8, 9, 2, 0, 4), (7, 108, 23, 27, 3, 0, 3),
         (11, 1052, 125, 243, 2, 1, 5), (12, 740, 44, 243, 2, 2, 6))
PESOS = 19, 31, 42
AJUSTES = ((0, -1, -1), (2, 0, 0), (2, 1, 0))
RAZON = Fraction(3, 2)
TRES = Fraction(3)
BASES = Fraction(729, 1024), Fraction(59049, 65536), Fraction(177147, 262144)


def marca(x):
    k, u = unidad(x)
    if u % 3 == 1:
        return 0
    if k >= 2 and u == 56:
        return 1
    if k >= 2 and u == 20:
        return 2
    return None


def par(y):
    while y % 2:
        y = paso(y)
    return y


def primeras():
    for l in range(1, 13):
        conteo = [0, 0, 0]
        for r in range(0, 1 << l, 4):
            salida = vuelta(r, l)
            if salida is None or salida[:2] != (l, True):
                continue
            _, _, p, v = salida
            x = next(n for n in range(r, 3 << l, 1 << l) if n % 3 == 2)
            y = v+3**p*(x >> l)
            assert vuelta(x+(3 << l), l) == (l, True, p, y+3**(p+1))
            k, u = unidad(y)
            # En la clase física la unidad se conoce módulo 3^(p+1-k).
            assert k < p+1
            if u % 3 == 1:
                conteo[0] += 1
            else:
                assert k >= 2 and p+1-k >= 4 and u in (20, 56)
                if u == 56:
                    assert (l, r, p, v) == (11, 1052, 5, 125)
                    conteo[1] += 1
                else:
                    assert (l, r, p, v) == (12, 740, 5, 44)
                    conteo[2] += 1
            assert marca(y) == marca(par(y))
        if l < 6:
            assert sum(conteo) == 0
        else:
            print('Plazo, salidas M, N, O', l, *conteo)
    assert conteo == [12, 0, 1]
    for t in (0, 3, 6):
        x, y = 740+4096*t, 44+243*t
        v = par(y)
        assert vuelta(x, 12) == (12, True, 5, y)
        assert marca(v) == 2
        print('Entrada, salida, par y unidad del par', x, y, v, unidad(v))
    assert marca(13028) == 0 and par(773) == 1160


def umbrales(pesos, ajustes):
    for l, r, y, b, m, destino, tau in FILAS:
        salto = 1 << l
        extra = (y+1)*salto-b*(r+1)
        assert extra > 0 and RAZON**tau*Fraction(b, salto) == BASES[destino]
        fila = []
        for fuente, peso in enumerate(pesos):
            d = tau+ajustes[fuente][destino]
            fila.append(d)
            assert d >= m
            factor = RAZON**d*pesos[destino]/peso
            # d-1 o menos, y d+1 o más, con la peor constante en cada lado.
            assert factor/RAZON*Fraction(y+1, r+1) < 1
            assert factor*RAZON*Fraction(b, salto) >= 1
            # En d, si d>m, la valoración de la entrada es al menos 4+d-m.
            minimo = 3**(4+d-m) if d > m else 1
            primero = r+1+salto*((-(r+1)*pow(salto, -1, 3)) % 3)
            pasos = max(0, (minimo-primero+3*salto-1)//(3*salto))
            inferior = primero+3*salto*pasos
            assert inferior >= minimo and (not pasos or inferior-3*salto < minimo)
            assert factor*(b+Fraction(extra, inferior))/salto < 1
        print('Pesos, fila, últimos exponentes de descenso', pesos, l, *fila)


def bordes(hasta):
    # Representantes físicos construidos por congruencias independientes.
    # Para cada s se comprueban los dos valores de la unidad binaria mod 4.
    cuenta = 0
    for l, r, y, b, m, destino, tau in FILAS:
        for k in range(1, hasta+1):
            tres = 3**(k+4)
            for u in range(1, 81):
                if u % 3 == 0:
                    continue
                a = (u*pow(2, -k, 81)) % 81
                t3 = ((3**k*a-r-1)*pow(2, -l, tres)) % tres
                for s in range(6):
                    dos = 1 << (s+2)
                    gana = 0
                    for impar in (1, 3):
                        t2 = ((impar*(1 << s)-y-1)*pow(b, -1, dos)) % dos
                        t = t3+tres*((t2-t3)*pow(tres, -1, dos) % dos)
                        x = r+(t << l)
                        z = y+b*t
                        v = par(z)
                        assert x % 12 == 8 and unidad(x) == (k, u)
                        assert unidad(z)[0] == 4-m and valoracion(z+1, 2) == s
                        assert marca(v) == destino
                        gana += v % 4 == 2
                        fuente = marca(x)
                        if fuente is None:
                            continue
                        j = max(0, k-4)
                        i = max(0, unidad(v)[0]-4)
                        origen = (x+1)//3**j << j
                        nuevo = (v+1)//3**i << i
                        assert nuevo == (z+1)*(3**min(s, m))//2**min(s, m)
                        assert (nuevo*PESOS[destino] < origen*PESOS[fuente]) == (
                            j+min(s, m) <= tau+AJUSTES[fuente][destino])
                        cuenta += 1
                    assert gana == 1
    print('Valoración máxima y comparaciones admitidas', hasta, cuenta)


def fallo(m, d):
    assert d >= m
    return sum(TRES**(r-d-4)/2**(r+(r < m)) for r in range(m+1))


def densidad():
    masas = [Fraction(0)]*3
    for l, _, _, _, m, destino, tau in FILAS:
        t = fallo(m, tau)
        masas[destino] += t/(1 << (l-2))
        for h in range(m-tau, 5):
            assert fallo(m, tau+h) == t*TRES**(-h)
    a, b, c = masas
    assert masas == [Fraction(97, 839808), Fraction(7, 20155392), Fraction(7, 120932352)]
    # 108 incluye las 54 unidades ternarias y las dos clases de fusión.
    total = sum(w*masa*TRES**(-AJUSTES[i][j]) for j, masa in enumerate(masas)
                for i, w in enumerate((27, 1, 1)))
    minimo = 27*a+b+c
    for i, j, x, y in ((0, 1, a, 27*b), (0, 2, a, 27*c), (1, 2, b, c)):
        assert BASES[i]*BASES[j]*RAZON**2 > 1
        # Extremos d≤0 y d≥4. Entre ellos e≤1-d.
        valores = [x]+[x*TRES**(-d)+y*TRES**(d-1) for d in (1, 2, 3)]+[27*y]
        d = AJUSTES[j][i]
        assert AJUSTES[i][j] == 1-d
        assert valores.count(min(valores)) == 1 and valores[d] == min(valores)
        minimo += valores[d]
        print('Par, índices del mínimo y cinco cotas en unidades del segundo coste',
              i, j, d, 1-d, *(v/y for v in valores))
    assert total == minimo
    fuera = Fraction(925, 1024)
    uniforme = fuera+29*(a+b+c)/108
    optimo = fuera+total/108
    anterior = fuera+Fraction(1, 1024)+28*(a+b)/108
    coste, ahorro = (a+b)/108, Fraction(1, 1024)-29*c/108
    assert anterior == Fraction(492130711, 544195584)
    assert anterior+coste-ahorro == uniforme
    print('Coste anterior, ahorro fila doce', coste, ahorro)
    print('Selección anterior, uniforme, ponderada', anterior, uniforme, optimo)
    print('Ahorro al ponderar, ahorro total', uniforme-optimo, anterior-optimo)
    assert optimo == Fraction(3932791493, 4353564672)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--valoracion', type=int, required=True)
    args = parser.parse_args()
    if args.valoracion < 11:
        parser.error('El cotejo de los umbrales necesita llegar a 11')
    primeras()
    umbrales((1, 1, 1), ((0, 0, 0),)*3)
    umbrales((50, 81, 110), AJUSTES)
    umbrales(PESOS, AJUSTES)
    bordes(args.valoracion)
    densidad()
