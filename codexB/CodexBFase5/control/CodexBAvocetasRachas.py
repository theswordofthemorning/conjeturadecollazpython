"""Primer peso, tabla periódica y margen óptimo para rachas de firmas.

Se usa el atajo T, columnas 1 <= i < 2**d y longitud en número de
columnas (L + 1 en Lean). Los enteros de Python no tienen un tope de bits.
"""

import argparse
import math
from functools import lru_cache


def exige(prueba, *datos):
    if not prueba:
        raise ValueError(datos)


def literal(i, d):
    w = 0
    for _ in range(d):
        if i % 2:
            i = (3 * i + 1) // 2
            w += 1
        else:
            i //= 2
    return w, i


def alza(firma, bit):
    w, y = firma
    t = y + 3 ** w * bit
    if t % 2:
        return w + 1, (3 * t + 1) // 2
    return w, t // 2


def registra(eventos, firma, d, i):
    w, y = firma
    z = 2 ** d * y % 3 ** w
    clave = w, z
    if clave not in eventos or (d, i) < eventos[clave]:
        eventos[clave] = d, i


def fusiones(longitud, techo):
    """Retiene la primera fecha conocida de cada llegada normalizada.

    Desde d=techo+1, una racha nueva que cruzara de una mitad a la
    siguiente incluiría 2**d-1 y superaría el techo. Se deduplican
    ventanas por su conjunto de firmas. El índice cero se guarda para
    sus levantamientos positivos. No sirve como primer índice de racha.
    """
    eventos = {}
    paso = lru_cache(maxsize=None)(alza)
    firmas = [(0, 0)]
    d = techo + 1
    for h in range(1, d + 1):
        firmas = [paso(f, b) for b in (0, 1) for f in firmas]
        inicio = 0
        for i, f in enumerate(firmas):
            if i and f != firmas[i - 1]:
                inicio = i
            if inicio and i - inicio + 1 == longitud and f[0] <= techo:
                registra(eventos, f, h, inicio)

    ventanas = {}
    for i in range(len(firmas) - longitud + 1):
        conjunto = frozenset(firmas[i:i + longitud])
        if len(conjunto) > 1 and max(conjunto)[0] <= techo:
            ventanas.setdefault(conjunto, i)
    visitadas = len(ventanas)
    cota = (2 * techo + 1) ** 2
    while ventanas:
        exige(d < cota, "cota de R1033", longitud, techo, d)
        nuevas = {}
        for conjunto, i in ventanas.items():
            for b in (0, 1):
                otras = frozenset(paso(f, b) for f in conjunto)
                if max(otras)[0] > techo:
                    continue
                j = i + (b << d)
                if len(otras) == 1:
                    exige(j > 0, "inicio cero")
                    registra(eventos, next(iter(otras)), d + 1, j)
                elif j < nuevas.get(otras, j + 1):
                    nuevas[otras] = j
        d += 1
        visitadas += len(nuevas)
        ventanas = nuevas
    return eventos, visitadas, d


def minimo(longitud, desde, maximo):
    for w in range(desde, maximo + 1):
        obj, _, _ = fusiones(longitud, w)
        if obj:
            exige(w == min(u for u, _ in obj), "mínimo", longitud)
            return w
    raise ValueError(("subir --peso-maximo", longitud, maximo))


def periodo(codigos, w):
    total, m = 2 * 3 ** (w - 1), 3 ** w
    # La rotación de un conjunto no vacío de unidades lo reparte en
    # órbitas de igual tamaño, divisor del cardinal y del orden de 2.
    for n in range(math.gcd(total, len(codigos)), 0, -1):
        if total % n or len(codigos) % n:
            continue
        p = total // n
        salto = pow(2, p, m)
        if all(x * salto % m in codigos for x in codigos):
            return p
    raise ValueError("sin período")


def todos(eventos, w):
    """Primera fecha de cada código en peso w+1, siendo w el mínimo."""
    modulo = 3 ** (w + 1)
    vuelta = 2 * 3 ** w
    tabla = [None] * modulo
    for (u, z), (d, _) in eventos.items():
        if u == w + 1:
            tabla[z] = d
    for (u, z), (d, _) in eventos.items():
        if u == w:
            # Una sola paridad impar en fecha k >= d. Los demás pasos
            # son pares. La primera vuelta cubre todos los códigos.
            potencia = pow(2, d, modulo)
            for k in range(d, d + vuelta):
                j = (3 * z + potencia) % modulo
                if tabla[j] is None or k + 1 < tabla[j]:
                    tabla[j] = k + 1
                potencia = 2 * potencia % modulo
    exige(all((v is None) == (z % 3 == 0) for z, v in enumerate(tabla)), w, "faltan códigos")
    return tabla


@lru_cache(maxsize=1)
def primera_columna(w):
    """Mínima altura de un representante para cada llegada sin normalizar."""
    tabla = [0]
    for j in range(1, w + 1):
        m = 3 ** j
        anterior, tabla = tabla, [math.inf] * m
        z = 1
        # Forma un único ciclo. La segunda pasada recoge los caminos
        # que cruzan el inicio. Más de una vuelta nunca reduce el costo.
        for _ in range(4 * m // 3):
            y = (z + m * (z % 2)) // 2
            impar = anterior[(z - 1) // 3] if z % 3 == 1 else math.inf
            tabla[y] = 1 + min(tabla[z], impar)
            z = y
        exige(z == 1, "vuelta", j)
        for y in range(m):
            if not y % 3:
                exige(tabla[y] == math.inf, "múltiplo de tres", j, y)
                continue
            z = 2 * y % m
            impar = anterior[(z - 1) // 3] if z % 3 == 1 else math.inf
            exige(tabla[y] < math.inf and tabla[y] == 1 + min(tabla[z], impar),
                  "ecuación de distancias", j, y)
    return tabla


def margen(tabla, w):
    """Para cada código, la fecha anterior a la primera es su última falta."""
    modulo = len(tabla)
    exige(modulo == 3 ** (w + 1), w, modulo)
    fechas = primera_columna(w + 1)
    optimo = None
    for z, e in enumerate(tabla):
        if e is None:
            continue
        y = pow(2, 1 - e, modulo) * z % modulo
        dato = e - fechas[y], fechas[y], y, e - 1, z
        if optimo is None or dato > optimo:
            optimo = dato
    c, d, y, h, z = optimo
    exige(c > 0 and h == d + c - 1 and tabla[pow(2, h, modulo) * y % modulo] == h + 1, w, optimo)
    # Como control adicional se comprueba directamente la copia de los
    # primeros representantes a la altura mínima más el margen.
    for y, d0 in enumerate(fechas):
        if d0 != math.inf:
            # Las fechas posteriores se verifican a través de cada
            # última falta, como en la deducción del margen.
            exige(tabla[pow(2, d0 + c, modulo) * y % modulo] <= d0 + c, w, y, d0, c)
    return optimo


def control_literal(hasta):
    mapas = {}
    for d in range(1, hasta + 1):
        maximos = {}
        anterior = None
        n = 0
        for i in range(1, 2 ** d):
            f = literal(i, d)
            n = n + 1 if f == anterior else 1
            anterior = f
            if n > maximos.get(f, 0):
                maximos[f] = n
        mapas[d] = maximos
    return mapas


def revisa(longitud, w, base, tabla, mapas):
    for d, maximos in mapas.items():
        real = {f for f, n in maximos.items() if n >= longitud and f[0] <= w + 1}
        calculado = set()
        for u, tiempos in [(w, base), (w + 1, tabla)]:
            modulo = 3 ** u
            inversa = pow(2, -d, modulo)
            entradas = tiempos.items() if u == w else enumerate(tiempos)
            for z, fecha in entradas:
                if fecha is not None and fecha <= d:
                    calculado.add((u, z * inversa % modulo))
        exige(real == calculado, "cotejo literal de las rachas", longitud, d)
        fechas = primera_columna(w + 1)
        if 3 ** (w + 1) <= 10000:
            for y in range(1, len(fechas)):
                exige((fechas[y] <= d) == ((w + 1, y) in maximos), "fecha original", w, y, d)


def calcula(longitud, w, mapas):
    eventos, visitadas, ultimo = fusiones(longitud, w + 1)
    base = {z: d for (u, z), (d, _) in eventos.items() if u == w}
    exige(min(u for u, _ in eventos) == w, "hay un peso menor", longitud, w)
    # La evaluación literal de cada intervalo emitido comprueba tanto
    # la dirección i como la firma de todas sus columnas.
    for (u, z), (d, i) in eventos.items():
        y = z * pow(2, -d, 3 ** u) % 3 ** u
        exige(i > 0 and i + longitud <= 2 ** d and
              all(literal(i + j, d) == (u, y) for j in range(longitud)),
              "testigo", longitud, u, z, d, i)
    d, i = min(testigo for (u, _), testigo in eventos.items() if u == w)
    y = literal(i, d)[1]
    tabla = todos(eventos, w)
    h = max(v for v in tabla if v is not None)
    c, d0, y0, fallo, z = margen(tabla, w)
    exige(d0 + c - 1 == fallo and z == pow(2, fallo, len(tabla)) * y0 % len(tabla),
          "testigo de margen", longitud)
    exige(h <= d + 2 * 3 ** w and c <= h - (w + 1), "techo", longitud)
    revisa(longitud, w, base, tabla, mapas)
    return (longitud, w, d, i, y, len(base), max(base.values()), periodo(base, w),
            h, c, d0, y0, visitadas, ultimo)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, default=12)
    p.add_argument("--peso-maximo", type=int, default=11)
    p.add_argument("--literal", type=int, default=12)
    a = p.parse_args()
    exige(2 <= a.hasta and a.peso_maximo >= 1 and a.literal >= 0, "parámetros")
    mapas = control_literal(a.literal)
    print("literal_hasta", a.literal)
    print("longitud w d i y codigos completa periodo H margen d_fallo y_fallo ventanas fin_busqueda")
    w = 1
    for longitud in range(2, a.hasta + 1):
        # Una racha contiene rachas de todas las longitudes inferiores.
        w = minimo(longitud, w, a.peso_maximo)
        print(*calcula(longitud, w, mapas), flush=True)


if __name__ == "__main__":
    main()
