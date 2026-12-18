"""Primer visitante por propagación ascendente de los orígenes. Contraste inverso."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path

INFINITO = 10**20


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def posicion(n, t):
    for _ in range(t):
        n = paso(n)
    return n


def nivel(y, tres):
    if not tres:
        return (y,)
    assert y % 3 != 0
    return y, y//3, 3*y+y%3


def fecha(visitas):
    if len(visitas) == 1:
        return visitas[0]
    c, i, d = visitas
    return min(c, max(i, d))


def ensayar(y, n, k):
    # Primera visita inversa. Se eliminan las ramas cuyo mínimo posible
    # en los pasos restantes todavía no podría ser menor.
    lista = [y]
    if y == 0:
        return INFINITO
    for d in range(k+1):
        siguiente = []
        for x in lista:
            if x < n:
                return d
            if x > (n+1)*3**(k-d)//2**(k-d):
                continue
            siguiente.append(2*x)
            if x % 3 == 2:
                siguiente.append((2*x-1)//3)
        lista = siguiente
        if not lista:
            break
    return INFINITO


def fisico(n, t, k, tres):
    return fecha(tuple(ensayar(s, n, k) for s in nivel(posicion(n, t), tres)))


def criba(t, k, tres, padres):
    # Q=floor(1+α(k−t−1)), para k=t vale cero.
    q = 0
    if k > t:
        q = 1
        while 3**q <= 2**(k-t-1):
            q += 1
    comun = (1 << t)*3**(max(q, 2) if tres else q)
    if tres:
        assert comun % 589824 == 0
        poblacion = (a+i for a in padres for i in range(0, comun, 589824))
        total = len(padres)*(comun//589824)
    else:
        poblacion = range(1, comun+1)
        total = comun
    # Para todas las palabras de longitud ≤ k los términos constantes
    # de T^d son < (3/2)^k. En la comparación escalada por 3·2^k,
    # clausurar el signo de todo coeficiente no nulo con holgura.
    traslado = comun * 100 * 3**k
    vivos = set()
    for a in poblacion:
        n = a+traslado
        y = n
        for _ in range(t):
            y = paso(y)
            if y < n:
                break
        else:
            if fecha(tuple(ensayar(z, n, k) for z in nivel(y, tres))) > k:
                vivos.add(a % comun)
    return comun, vivos, Fraction(len(vivos), total)


def octava(k, t, tres, tabla, padres, limite, contraste):
    assert k >= t >= 0 and (not tres or t >= 16)
    N = 1 << k
    datos = Counter()
    etiquetas = set()
    centros = set()
    modulo, vivos, densidad = criba(t, k, tres, padres)
    for n in range(N, 2*N):
        if not tres or n % 589824 in padres:
            datos['base'] += 1
            y = posicion(n, t)
            sitios = nivel(y, tres)
            relojes = tuple(tabla.get(z, (INFINITO, 0))[0] for z in sitios)
            d = fecha(relojes)
            if contraste or d > k:
                assert min(k+1, fisico(n, t, k, tres)) == min(k+1, d)
            datos['afin'] += n % modulo in vivos
            datos['discrepan'] += (n % modulo in vivos) != (d > k)
            if d > k:
                assert y not in centros and all(posicion(n, i) >= n for i in range(t+1))
                centros.add(y)
                datos['corto'] += 1
                if d == INFINITO:
                    datos['real'] += 1
                else:
                    # Si el éxito es doble, un sitio de máximo reloj
                    # de esa pareja tiene reloj d. En empate se usa el centro.
                    s = relojes.index(d)
                    z = sitios[s]
                    m = tabla[z][1]
                    assert 0 < m < n and posicion(m, d) == z
                    assert all(posicion(m, i) >= n for i in range(1, d+1))
                    if d <= 32:
                        assert ensayar(z, n, d) == d
                    datos['maximo'] = max(d, datos['maximo'])
                    for a in range(1, k-t+1):
                        z = paso(z)
                        if z < N:
                            assert posicion(m, d+a) == z
                            clave = s, m, a, y % 3
                            assert clave not in etiquetas
                            etiquetas.add(clave)
                            datos['sale'] += 1
                            break
                    else:
                        datos['sigue'] += 1
        anotar(n, tabla, limite)
    assert datos['corto'] == datos['real']+datos['sigue']+datos['sale']
    print(k, t, 3 if tres else 1, *(datos[c] for c in
          ('base', 'corto', 'real', 'sigue', 'sale', 'afin', 'discrepan', 'maximo')), densidad)


def anotar(n, tabla, limite):
    y = n
    for d in range(limite+1):
        if y < n or (n == 1 and d == 2):
            return
        if d < tabla.get(y, (INFINITO, 0))[0]:
            tabla[y] = d, n
        y = paso(y)
    raise ValueError(f"Falta testigo de caída de {n} con límite {limite}")


def medir(casos, archivo, limite, contraste):
    padres = {int(linea.split()[0]) for linea in archivo.read_text().splitlines()}
    assert len(padres) == 6800 and 212383 in padres
    print("k t ensayo poblacion corto real sigue sale afin discrepancias maximo_tardio densidad_afin")
    for caso in casos:
        k, t, ensayo = map(int, caso.split('/'))
        assert ensayo in (1, 3)
        tabla = {}
        for n in range(1, 1 << k):
            anotar(n, tabla, limite)
        octava(k, t, ensayo == 3, tabla, padres, limite, contraste)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--limite", required=True, type=int)
    p.add_argument("--contraste", action="store_true")
    p.add_argument("--casos", nargs="+", required=True)
    a = p.parse_args()
    medir(a.casos, a.padres, a.limite, a.contraste)
