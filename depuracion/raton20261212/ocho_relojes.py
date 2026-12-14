"""Control entero de las ocho parejas y de la espera común de los siete saltos."""

import argparse

# (k inicial, reloj de x, peso ajustado, menor de los dos sitios)
TABLAS = {
    "A": (84932590215291369900279122419081, 107, 54, 456566294437931718662829103),
    "B": (104798756987843166598191777, 88, 46, 45017926655119698566575),
    "C": (61702035833798599934653109772957082872568481, 147, 78,
          85199933977212943282759039677263863279),
}


def paso(n):
    if n % 2:
        return (3*n+1)//2
    return n//2


def rama(x, n):
    sitios = [x]
    for _ in range(n):
        sitios.append(paso(sitios[-1]))
    return sitios


def columna(k):
    valores = [15*k+11]
    for _ in range(7):
        valores.append(9*valores[-1]+2)
    return valores


def verificar_tabla(tipo, v):
    base, i, peso, z0 = TABLAS[tipo]
    k = base + 2**i*v
    z = z0+15*3**peso*v
    for menor in (0, 1):
        for j, inicio in enumerate(columna(k >> menor)):
            camino = rama(inicio, i-menor)
            if tipo == "A":
                esperado = z+int(j == 0)
            elif tipo == "B":
                esperado = z+int(j > 0 or menor)
            else:
                esperado = z+int(j == 0 and not menor)
            assert camino[-1] == esperado
            assert sum(n % 2 for n in camino[:-1])+2*j == peso


def verificar_cruce(k, x, H):
    w = x[1][88]
    assert w % 15 == 11 and 34919*w < 15*k+11 < 34920*w
    rutas = [rama(n, H-88) for n in columna(w//15)]
    assert x[0][147] != rutas[0][59]
    for j in range(1, 8):
        assert x[j][88] == w and x[0][147] == rutas[j][59]
        comunes(rutas[0], rutas[j])
    return w


def construir(tipo, H, copia=0):
    base, i, _, z0 = TABLAS[tipo]
    # Obtener la pendiente de dos evaluaciones independientes de R y T.
    pendiente = rama(columna(base+2**i)[0], i)[-1]-rama(columna(base)[0], i)[-1]
    r = H-i
    if r < 3:
        raise ValueError("El tiempo adicional debe ser al menos tres")
    l, impar = divmod(r-3, 2)
    modulo = 2**r
    # Tras l pares, la entrada inferior ha de ser 4 mod 8 o 2 mod 16.
    unidad = (1 if impar else 3)*pow(3**l, -1, 16 if impar else 8)
    v = ((1+4**l*unidad-z0)*pow(pendiente, -1, modulo)) % modulo + modulo*copia
    return base+2**i*v


def comunes(a, b):
    assert a[-1] == b[-1] and a[-1] > 2
    assert set(a[:-1]).isdisjoint(b) and set(b[:-1]).isdisjoint(a)


def verificar_espera(tipo, H, copia, limite):
    k = construir(tipo, H, copia)
    x = [rama(n, H) for n in columna(k)]
    y = [rama(n, H-1) for n in columna(k//2)]
    final = x[0][-1]
    for j in range(1, 8):
        comunes(x[0], x[j])
    if tipo == "A":
        for j in range(8):
            assert x[j][107] == y[j][106]
            if j:
                comunes(y[0], y[j])
    else:
        for j in range(8):
            comunes(x[0], y[j])
    if tipo == "C":
        w = verificar_cruce(k, x, H)
        if copia == 0:
            print("Cruce", H, "x", x[0][0], "w", w)
    n = final
    for pasos in range(limite+1):
        if n == 1:
            return k, final, pasos
        n = paso(n)
    raise ValueError(f"Falta comprobar la llegada a 1 en el ejemplo {tipo}, H={H}")


def contar(h):
    # Un período binario completo del índice k. Las igualdades incluyen los pesos.
    conteo = [0]*4
    for k in range(2**(h+1)):
        x, y = columna(k), columna(k//2)
        mayor, menor = [], []
        for j in range(8):
            for n, t, valores in [(x[j], h+1, mayor), (y[j], h, menor)]:
                camino = rama(n, t)
                valores.append((camino[-1], sum(u % 2 for u in camino[:-1])+2*j))
        directa = mayor[0] in mayor[1:]
        ocho = mayor == menor
        conteo[2*int(directa)+int(ocho)] += 1
    return conteo


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--horizontes", type=int, nargs="+", required=True)
    opciones.add_argument("--copias", type=int, required=True)
    opciones.add_argument("--limite", type=int, required=True)
    opciones.add_argument("--periodos", type=int, nargs="+", required=True)
    args = opciones.parse_args()
    for tipo, (base, i, peso, z) in TABLAS.items():
        for v in [0, 1, 2, 7, 2**80, 2**255-1]:
            verificar_tabla(tipo, v)
        print(tipo, "base", base, "pasos", i, i-1, "peso ajustado", peso, "Z", z)
        for H in args.horizontes:
            if H < i+3:
                continue
            for copia in range(args.copias):
                k, M, pasos = verificar_espera(tipo, H, copia, args.limite)
                print(tipo, H, copia, "k", k, "M", M, "pasos desde M hasta 1", pasos)
    print("h, total, ninguna, sólo ocho, sólo directa, ambas")
    for h in args.periodos:
        valores = contar(h)
        print(h, sum(valores), *valores)
