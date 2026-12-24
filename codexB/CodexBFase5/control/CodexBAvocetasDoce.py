"""Control entero de los doce orígenes. Completa desde K=65 la tabla inicial hasta 64."""

import argparse
from bisect import bisect_left, bisect_right
from itertools import permutations


X = 158866614272
INICIALES = [(0, 0, 1), (1, 0, 4), (2, 2, 152)]
NUEVOS = sorted((b-2*w, w, X) for b, tope in [(71, 3), (74, 4)] for w in range(tope+1))


def exigir(valor, datos):
    if not valor:
        raise ValueError(datos)


def techo(a, b):
    return -((-a)//b)


def interseccion(h, r, error, p, q):
    """Corta 0 ≤ z ≤ 1 con a*z ≤ b y c*z ≤ d. Devuelve extremos x/y y u/v."""
    a = 2*r-h
    b = h*q+error-r*(p+q)
    c = h-2*(r+1)
    d = (r+1)*(p+q)+error-h*q
    if b < min(0, a) or d < min(0, c):
        return None
    x, y, u, v = 0, 1, 1, 1
    if b < 0:
        x, y = -b, -a
    elif b < a:
        u, v = b, a
    if d < 0 and -d*y > -c*x:
        x, y = -d, -c
    elif d >= 0 and d*v < c*u:
        u, v = d, c
    if x*v <= u*y:
        return x, y, u, v
    return None


def intervalo(h, error, r, s, x, y, u, v):
    """Para la segunda pareja cada extremo se obtiene con una función monótona de z."""
    abajo = min(techo(h*(x+y*s)-error*y, 2*x+y*(r+s)),
                techo(h*(u+v*s)-error*v, 2*u+v*(r+s)))-1
    arriba = max((h*(x+y*s)+error*y)//(2*x+y*(r+s)),
                 (h*(u+v*s)+error*v)//(2*u+v*(r+s)))
    return abajo, arriba


def franjas(n, h, potencias):
    """Cubre el suelo de h*3^a/(3^a+2^n) para todo a no negativo."""
    largo = 1 << n
    i = bisect_right(potencias, largo//h)
    j = bisect_left(potencias, largo*h)
    yield 0, None
    for a in range(i, j):
        p = potencias[a]
        yield (h*p)//(p+largo), a
    yield h-1, None


def segunda(n, bits, potencias):
    """m = K+4-t, c = b-v. Incluye todos los enteros c y sus extremos agrupados."""
    h = 1 << bits
    datos = [(0, 0, None), (h-1, 0, None)]
    for m in range(n+1):
        for valor, c in franjas(m, h, potencias):
            if c is not None:
                datos.append((valor, m, c))
        for j in range(1, bits+1):
            valor = h//(1+(3**j << m))
            if not valor:
                break
            datos.append((valor, m, -j))
    datos.sort(key=lambda fila: fila[0])
    return datos


def primera(k, bits, potencias):
    """R816. Para k grande el redondeo por una sola unidad es suficiente."""
    h = 1 << bits
    n = k+4
    if k >= 4*(bits+4)+6:
        for valor, a in franjas(n, h, potencias):
            yield valor, a, 1
        return
    for a in range(n+1):
        p = 3**a
        error = min(techo(32*h, 1 << a), techo(1024*6**a*h, 1 << k))
        yield h*p//(p+(1 << n)), a, error


def pendientes(hasta, bits):
    """R815–820. Los dos bordes redondean hacia fuera. Se rechaza todo caso sin explicar."""
    h = 1 << bits
    n = hasta+4
    potencias = [1]
    while potencias[-1] < 1 << (n+bits):
        potencias.append(3*potencias[-1])
    datos = segunda(n, bits, potencias)
    base = [v for v, _, _ in datos]
    total = cruces = iguales = 0
    for k in range(65, hasta+1):
        for valor, a, error in primera(k, bits, potencias):
            total += 1
            for p, q in permutations(range(4), 2):
                z = interseccion(h, valor, error, p, q)
                if z is None:
                    continue
                r, s = sorted({0, 1, 2, 3}-{p, q})
                for r, s in ((r, s), (s, r)):
                    cruces += 1
                    bajo, alto = intervalo(h, error, r, s, *z)
                    for i in range(bisect_left(base, bajo), bisect_right(base, alto)):
                        _, m, c = datos[i]
                        if m > k+4:
                            continue
                        exigir(c is not None and r and s and
                               3**max(0, c)*r == s*(3**max(0, -c) << m),
                               ("Revisar pendiente", k, a, p, q, r, s, m, c, error))
                        iguales += 1
    print("K desde 65 hasta", hasta, "filas de la segunda tabla", len(datos))
    print("Casillas de la primera, cruces, coincidencias de pendientes", total, cruces, iguales)
    print("Casillas restantes con pendientes distintas", 0)


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def trayecto(x, n):
    valores = [x]
    for _ in range(n):
        x = paso(x)
        valores.append(x)
    return valores


def parejas(ramas, desde):
    visitas = [set(r[desde:]) for r in ramas]
    for p, q, r in [(1, 2, 3), (2, 1, 3), (3, 1, 2)]:
        if visitas[0] & visitas[p] and visitas[q] & visitas[r]:
            return True
    return False


def local():
    """Compara la tabla de R824 con todos los valores positivos de la cota de R822."""
    vistos = []
    for v in (1, 3, 9, 11):
        for y in range(1, 131):
            for r, s in permutations((1, 2, 3), 2):
                a = trayecto(y+v*r, 4)
                for m in (0, 1):
                    b = trayecto(y+v*s, 4-m)
                    if a[-1] != b[-1]:
                        continue
                    if r*3**sum(t%2 for t in a[:-1]) == (s << m)*3**sum(t%2 for t in b[:-1]):
                        vistos.append((v, y, m, r, s))
    exigir(vistos == [(1, 1, 1, 2, 3), (3, 2, 1, 2, 1),
                      (9, 1, 1, 2, 3), (11, 2, 1, 2, 1)], vistos)
    print("Paso residual, valor, desfase y prefijos de la pareja local", vistos)


def llegadas(e, potencia):
    """R825–827. Se salta cada racha par sin perder visitas a 1 o 2."""
    meta, p = (2, 3) if e%2 else (1, 1)
    x = trayecto(meta+potencia*p, 4)[-1]
    y = x
    k = impares = 0
    while impares+2 <= e and k <= 4*e+2:
        if y == meta:
            yield k, e-2-impares, x
        if y%2:
            y = (3*y+1)//2
            impares += 1
            k += 1
        else:
            ceros = (y & -y).bit_length()-1
            if meta == 2 and y > 2 and y == 1 << ceros:
                ceros -= 1
            k += ceros
            y >>= ceros


def exponentes(hasta, corte):
    exigir(3**(corte+1) > 2**(hasta+5), "Aumentar el corte de exponentes")
    potencia = 3
    nuevos = []
    for e in range(2, corte+1):
        potencia *= 3
        for k, w, x in llegadas(e, potencia):
            z = trayecto(x, k)
            exigir(z[-1] == 1+e%2 and w+sum(t%2 for t in z[:-1])+2 == e, (e, k))
            c = (9 << k)*3**w
            exigir(0 < x < c and x%3 and potencia <= 1 << (k+5), (e, k, w, x))
            ramas = [trayecto(x+c*p, k+4) for p in range(4)]
            exigir(parejas(ramas, 0), (e, k, w, x, "sin parejas"))
            hereda = k > 0 and parejas(ramas, 1)
            print("e K w x y herencia", e, k, w, x, hereda)
            if not hereda and k <= hasta:
                nuevos.append((k, w, x))
    exigir(sorted(nuevos) == [a for a in NUEVOS if a[0] <= hasta], nuevos)
    print("Orígenes adicionales", sorted(nuevos))


def ejemplos():
    for d in (70, 73):
        i = 11767897353
        entradas = [8+18*(i+(p << d)) for p in range(4)]
        ramas = [trayecto(x, d+5) for x in entradas]
        exigir(not (entradas[0] in [2**(d+1), 2**(d+2)] or
                    (ramas[0][d-1] == 152 and sum(y%2 for y in ramas[0][:d-1]) == 2)), d)
        exigir(parejas(ramas, 0), d)
        print("Columna", d, i, entradas)
        for p in range(4):
            for q in range(p+1, 4):
                for a, u in enumerate(ramas[p]):
                    for b, v in enumerate(ramas[q]):
                        if u == v:
                            print("Cita p q i j valor", p, q, a, b, u)


def conteos(hasta):
    """R739, R812 y R814. Cuenta por estados módulo 9*3^w sin enumerar los índices."""
    niveles = [[int(w == 0 and y == 4) for y in range(9*3**w)] for w in range(5)]
    suma = [0]*(hasta+1)
    inicial = [0]*(hasta+1)
    for j in range(hasta+1):
        for k, w, x in INICIALES+NUEVOS:
            if j+k <= hasta:
                cantidad = niveles[w][x%len(niveles[w])]
                suma[j+k] += cantidad
                if k <= 2:
                    inicial[j+k] += cantidad
        niveles = [[fila[2*y%len(fila)]+(niveles[w-1][(2*y-1)//3%len(niveles[w-1])]
                                        if w and y%3 == 2 else 0)
                    for y in range(len(fila))] for w, fila in enumerate(niveles)]
    exigir(sum(suma[:64]) == 744, suma[:64])
    exigir([suma[d] for d in range(64, 75)] == [36, 38, 38, 40, 42, 41, 43, 45, 49, 51, 49],
           suma[64:75])
    for d in range(74, hasta+1-4*486):
        exigir(suma[d+1944]+6*suma[d+972]+suma[d] ==
               4*suma[d+1458]+4*suma[d+486]+486**3, d)
    print("d, tres familias iniciales, nueve adicionales, doce en total")
    for d in sorted(set(range(64, 81)) | {100, 128, 256, 512, 1024, 2048, hasta}):
        if d <= hasta:
            print(d, inicial[d], suma[d]-inicial[d], suma[d])
    print("Hasta profundidad", hasta, "suma de las doce", sum(suma))
    print("Cuartas diferencias verificadas", max(0, hasta+1-74-4*486))


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ventana", type=int, default=4096)
    p.add_argument("--precision", type=int, default=48)
    p.add_argument("--exponentes", type=int, default=4096)
    a = p.parse_args()
    exigir(a.ventana >= 75 and a.precision > 0 and a.exponentes >= 24, a)
    print(a)
    pendientes(a.ventana, a.precision)
    local()
    exponentes(a.ventana, a.exponentes)
    ejemplos()
    conteos(a.ventana-1)
    print("OK")


if __name__ == "__main__":
    principal()
