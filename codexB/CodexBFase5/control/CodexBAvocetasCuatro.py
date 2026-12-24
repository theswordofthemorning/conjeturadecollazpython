"""R756–796. Dos parejas entre cuatro columnas de la V, con plazo d+5.

No presupone que las tres familias sean exhaustivas. Un origen nuevo se imprime
con su peso y destino. Los filtros son necesarios. Cada caso que sobrevive se
comprueba por iteración entera. El segundo método enumera los restos binarios.
"""
import argparse
from functools import lru_cache
from itertools import permutations, product


def exigir(valor, datos):
    if not valor:
        raise ValueError(datos)


def paso(x):
    return (3*x+1) >> 1 if x & 1 else x >> 1


def tramo(x, n):
    w = 0
    for _ in range(n):
        w += x & 1
        x = paso(x)
    return x, w


def camino(x, n):
    a = {x}
    for _ in range(n):
        x = paso(x)
        a.add(x)
    return a


def dos(x, c, n):
    a, b, e, f = [camino(x+c*p, n) for p in range(4)]
    return bool((a & b and e & f) or (a & e and b & f) or (a & f and b & e))


@lru_cache(maxsize=None)
def bloque(d):
    return [(y, 3**w) for y, w in (tramo(x, d) for x in range(1 << d))]


def prepara(n, trozo):
    largos = [trozo]*(n//trozo)+[n%trozo]
    return [(d, (1 << d)-1, bloque(d)) for d in largos if d]


def rapido(x, tabla):
    for d, mascara, datos in tabla:
        y, pendiente = datos[x & mascara]
        x = (x >> d)*pendiente+y
    return x


def cota_dos(k, a, p, q):
    """R782–784. Máxima separación permitida por el segundo encuentro.

    Si el determinante se anula se omite este filtro para todo el grupo.
    Se prueban ambas orientaciones de la otra pareja. Al menos un reloj
    puede llevarse al final de la ventana. El otro recorre t de 0 a n.
    """
    n = k+4
    largo = 1 << n
    d = 3**a-largo
    coef = largo*q-3**a*p
    m = (3**a << (n-a))-largo
    r, s = sorted({0, 1, 2, 3}-{p, q})
    cota = 0
    for i, j in ((r, s), (s, r)):
        for b in range(max(0, a-4), min(n, a+4)+1):
            potencia = 3**b
            h = (potencia << (n-b))-largo
            for t in range(n+1):
                v0 = max(0, a-max(4, n-t))
                v1 = min(t, a+max(0, t-k))
                factor = 3**v0 << (n-t)
                for v in range(v0, v1+1):
                    u = potencia-factor
                    determinante = coef*u+d*(potencia*i-factor*j)
                    if not determinante:
                        return None
                    g = (factor << (t-v))-largo
                    if determinante > 0:
                        techo = max(0, u*m)+max(d*g, -d*h)
                    else:
                        techo = max(0, -u*m)+max(-d*g, d*h)
                    cota = max(cota, techo//abs(determinante))
                    factor *= 3
    return cota


def intervalos(k):
    """R778 y R781. Intersección de 0 < x < C con C*A-M <= D*x <= C*A."""
    n = k+4
    largo = 1 << n
    for a in range(n+1):
        potencia = 3**a
        d = potencia-largo
        m = (potencia << (n-a))-largo
        for p, q in permutations(range(4), 2):
            coef = largo*q-potencia*p
            c = 9 << k
            # Prueba de imposibilidad para toda separación a partir de la mínima.
            if d > 0 and (coef <= 0 or (coef-d)*c > m):
                continue
            if d < 0 and (coef <= d or coef*c > m):
                continue
            tope = cota_dos(k, a, p, q)
            for w in range(2*k+10):
                if tope is not None and c > tope:
                    break
                h = coef*c
                if d > 0:
                    bajo, alto = -((m-h)//d), h//d
                else:
                    bajo, alto = -((-h)//d), (h-m)//d
                bajo, alto = max(bajo, 1), min(alto, c-1)
                if bajo <= alto:
                    yield w, c, p, q, bajo, alto
                c *= 3


def temprano(k, trozo):
    n = k+4
    tabla = prepara(n, trozo)
    aciertos = set()
    rangos = columnas = primeras = 0
    for w, c, p, q, bajo, alto in intervalos(k):
        r, s = sorted({0, 1, 2, 3}-{p, q})
        rangos += 1
        columnas += alto-bajo+1
        for x in range(bajo, alto+1):
            if x%3 and rapido(x+c*p, tabla) == x+c*q:
                exigir(tramo(x+c*p, n)[0] == x+c*q, (k, w, x, p, q))
                primeras += 1
                if camino(x+c*r, n) & camino(x+c*s, n):
                    aciertos.add((w, x))
    return rangos, columnas, primeras, aciertos


def por_restos(k):
    """Segundo método sin cotas de pendientes ni de determinantes."""
    n = k+4
    largo = 1 << n
    aciertos = set()
    for r in range(largo):
        z, a = tramo(r, n)
        d = 3**a-largo
        for p, q in permutations(range(4), 2):
            c = 9 << k
            for w in range(2*k+10):
                l, resto = divmod(c*(q-p)+r-z, d)
                if not resto:
                    x = largo*l+r-c*p
                    if 0 < x < c and x%3:
                        i, j = sorted({0, 1, 2, 3}-{p, q})
                        exigir(tramo(x+c*p, n)[0] == x+c*q, (k, w, x))
                        if camino(x+c*i, n) & camino(x+c*j, n):
                            aciertos.add((w, x))
                c *= 3
    return aciertos


def anteriores(datos):
    """R778 y R786. Se alarga un paso la ventana de un destino ya admitido."""
    resultado = {(w, 2*y) for w, y in datos}
    for w, y in datos:
        x, resto = divmod(2*y-1, 3)
        if w and not resto and x%3:
            resultado.add((w-1, x))
    return resultado

def indice_dos(a, b, c):
    # a, b y c cuentan los pares antes, entre y después de los dos impares
    # desde 4+9i. El paso inicial de la V se retiró.
    j = a+b+c+2
    x, resto = divmod((152 << j)-(3 << a)-(1 << (a+b+1)), 9)
    if not resto and x%9 == 4:
        return (x-4)//9
    return None


def huecos(d):
    if d >= 4:
        for a in range(d-3):
            for b in range(d-3-a):
                yield a, b, d-4-a-b


def formas(d):
    resultado = {(x-8)//18 for x in (1 << (d+1), 1 << (d+2)) if x%18 == 8}
    for a, b, c in huecos(d):
        i = indice_dos(a, b, c)
        if i is not None:
            resultado.add(i)
    return resultado


def inserta(i, t, w):
    y, u = tramo(4+9*i, t)
    exigir(u == w, (i, t, w))
    periodo = 6*3**u
    carga, resto = divmod((1 << periodo)-1, 9*3**u)
    exigir(not resto, u)
    return i+(y*carga << t)


def reconstruye(raices, a, b, c):
    i = raices[a%6, b%18, c%54]
    for _ in range(a//6):
        i = inserta(i, 0, 0)
    for _ in range(b//18):
        i = inserta(i, a+1, 1)
    for _ in range(c//54):
        i = inserta(i, a+b+2, 2)
    return i


def comprueba_semillas(hasta):
    raices = {}
    for a, b, c in product(range(6), range(18), range(54)):
        i = indice_dos(a, b, c)
        if i is not None:
            raices[a, b, c] = i
            exigir(tramo(4+9*i, a+b+c+2) == (152, 2), (a, b, c, i))
    print("Semillas de peso dos", len(raices), "profundidad máxima",
          max(sum(r)+4 for r in raices))
    conteos = []
    reconstruidas = 0
    for d in range(hasta+1):
        indices = set()
        for a, b, c in huecos(d):
            i = indice_dos(a, b, c)
            exigir((i is not None) == ((a%6, b%18, c%54) in raices), (a, b, c))
            if i is not None:
                exigir(i not in indices and i == reconstruye(raices, a, b, c), (d, i))
                exigir(tramo(8+18*i, d-1) == (152, 2), (d, i))
                indices.add(i)
                reconstruidas += 1
        conteos.append(len(indices)+int(d%6 in (1, 2)))
        if d >= 110:
            exigir(conteos[d]+conteos[d-108] == 2*conteos[d-54]+54, d)
    print("Reconstrucciones", reconstruidas, "profundidades de 0 a", hasta)
    print("Predicción desde d=2 hasta d=" + str(min(hasta, 109)), *conteos[2:110])


def barrido(hasta, restos, directo, trozo):
    datos = {(0, 1)}
    origenes = [(0, 0, 1)]
    exigir([x for x in range(1, 9) if dos(x, 9, 4)] == [1], "ventana local")
    print("K intervalos candidatos primera tempranas destinos nuevas columnas_en_d=K-1")
    for k in range(1, hasta+1):
        t, c, p, aciertos = temprano(k, trozo)
        if k <= restos:
            otras = por_restos(k)
            exigir(otras == aciertos, (k, "diferencia entre métodos", otras ^ aciertos))
        heredados = anteriores(datos)
        nuevos = aciertos-heredados
        origenes.extend((k, w, x) for w, x in sorted(nuevos))
        datos = heredados | aciertos
        for w, x in datos:
            paso_fila = (9 << k)*3**w
            exigir(0 < x < paso_fila and x%3 and w <= 2*k+9, (k, w, x))
            exigir(dos(x, paso_fila, k+4), (k, w, x))
        d = k-1
        indices = {(x-8)//18 for w, x in datos if not w and x%18 == 8}
        if d <= directo:
            reales = {i for i in range(1 << d) if dos(8+18*i, 18 << d, d+5)}
            exigir(indices == reales, (d, "iteración literal", indices ^ reales))
        previstas = formas(d)
        exigir(previstas <= indices, (d, "faltan familias", previstas-indices))
        if indices != previstas:
            print("Cuartas", d, sorted(indices-previstas))
        print(k, t, c, p, len(aciertos), len(datos), len(nuevos), len(indices))
    print("Orígenes (K, peso, destino)", origenes)


def principal():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--ventana", type=int, default=64)
    argumentos.add_argument("--restos", type=int, default=12)
    argumentos.add_argument("--directo", type=int, default=14)
    argumentos.add_argument("--trozo", type=int, default=12)
    argumentos.add_argument("--profundidad", type=int, default=172)
    a = argumentos.parse_args()
    exigir(min(a.ventana, a.trozo) > 0 and min(a.restos, a.directo, a.profundidad) >= 0, a)
    print(a)
    comprueba_semillas(a.profundidad)
    barrido(a.ventana, a.restos, a.directo, a.trozo)
    print("OK")


if __name__ == "__main__":
    principal()
