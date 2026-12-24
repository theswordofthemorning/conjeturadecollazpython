"""Finales de paridad admisibles al variar la longitud del principio libre."""

import argparse
from bisect import bisect_left
import csv
from fractions import Fraction
from pathlib import Path


TERCIO = Fraction(1, 3)


def exige(p, *datos):
    if not p:
        raise ArithmeticError(datos)


def minimos(n):
    m = [0]
    for j in range(1, n+1):
        m.append(m[-1] + (3**m[-1] < 1 << j))
    return m


def fase(j, m):
    return Fraction(1 << j, 3**m[j])


def margen(d):
    b = 0
    while 2**(b+d) > 3**b:
        b += 1
    exige(b <= 2*d, d)
    return b


def paso(y):
    return (3*y+1)//2 if y%2 else y//2


def muestra(z, n):
    x, w = z, [0]
    for _ in range(n):
        w.append(w[-1]+x%2)
        x = paso(x)
    return w, ((1 << n)*x-z*3**w[-1])*3**(n-w[-1])


def sumando(w):
    # Unidades de 3^(-largo) para un recorrido dado por sus pesos.
    e = 0
    for j in range(len(w)-1):
        if w[j+1] > w[j]:
            e = 3*e + (1 << j)
    return e*3**(len(w)-1-w[-1])


def optimos(i, h, g, datos):
    """Pérdidas en unidades de 3^(-i-h), o None si no cabe el principio."""
    referencia = sumando(g + [g[-1]+1])
    prefijos = {}
    for y, (w, coste) in enumerate(datos):
        peso = max(g[i+j]-w[j] for j in range(h))
        if peso > i:
            yield None, None
            continue
        if peso not in prefijos:
            q = [max(k, peso+j-i) for j, k in enumerate(g[:i+1])]
            exige(q[0] == 0 and q[-1] == peso, i, h, peso, g)
            prefijos[peso] = q, sumando(q)*3**h, (1 << i)*3**(i-peso)
        q, base, razon = prefijos[peso]
        perdida = referencia - base - razon*coste
        exige(perdida >= 0, i, h, g, y, perdida)
        yield perdida, q


def por_enteros(datos, hasta):
    """Control sin fórmula de pesos óptimos. Todas las clases, óptimo y unicidad."""
    m = minimos(hasta)
    grupos = sorted(datos)
    for n in range(2, hasta+1):
        actuales = {h: [None]*(1 << h) for h in grupos if h <= n}
        for z in range(1 << n):
            x, w = z, [0]
            cola = []
            for j in range(n):
                if 3**w[-1] < 1 << j:
                    break
                if n-j in actuales:
                    cola.append((n-j, x%(1 << (n-j))))
                w.append(w[-1]+x%2)
                x = paso(x)
            else:
                coste = ((1 << n)*x-z*3**w[-1])*3**(n-w[-1])
                for h, y in cola:
                    v = actuales[h][y]
                    if v is None or v[0] < coste:
                        actuales[h][y] = coste, 1, w[:n-h+1]
                    elif v[0] == coste:
                        actuales[h][y] = coste, v[1]+1, None
        maximo = max(v[0] for v in next(iter(actuales.values())) if v)
        exige(maximo == sumando(m[:n]+[m[n-1]+1]), n, maximo)
        for h, tabla in actuales.items():
            superior = optimos(n-h, h, m[:n], datos[h])
            for y, (a, (dif, q)) in enumerate(zip(tabla, superior, strict=True)):
                b = None if dif is None else (maximo-dif, 1, q)
                exige(a == b, n, h, y, a, b)


def por_visitas(b, h, g):
    """Probar todos los v del tramo libre para una guía local, incluida la frontera."""
    n = b+h
    mejor = [None]*(1 << h)
    for v in range(1 << n):
        x = v
        w = 0
        for j, minimo in enumerate(g):
            if w < minimo:
                break
            if j == b:
                y = x%(1 << h)
            w += x%2
            x = paso(x)
        else:
            valor = ((1 << n)*x-v*3**w)*3**(n-w)
            if mejor[y] is None or valor > mejor[y]:
                mejor[y] = valor
    techo = max(mejor)
    return [techo-v for v in mejor]


def acepta(valores, ancho, escala):
    return sum(1 << y for y, a in enumerate(valores)
               if a is not None and a*ancho.denominator <= ancho.numerator*escala)


def combina(celdas, izq, der, bits):
    if izq >= der:
        return
    if celdas:
        a, b, f = celdas[-1]
        exige(b == izq, izq, b)
        if f == bits:
            celdas[-1] = a, der, f
            return
    celdas.append((izq, der, bits))


def divide(celdas, izq, der, valores, tope):
    """En (izq,der] cada precio es un múltiplo fijo de la fase."""
    n, q = tope.numerator, tope.denominator
    activos, salidas = 0, {}
    for y, a in enumerate(valores):
        bit = 1 << y
        if a*q*izq.numerator >= n*izq.denominator and a > 0:
            continue
        activos |= bit
        if a*q*der.numerator > n*der.denominator:
            limite = Fraction(n, a*q)
            salidas[limite] = salidas.get(limite, 0) | bit
    for t in sorted(salidas):
        combina(celdas, izq, t, activos)
        izq = t
        activos ^= salidas[t]
    combina(celdas, izq, der, activos)


def celdas_para(h, datos, anchos, literal):
    b = margen(h-1)
    n = b+h
    m = minimos(n)
    base = {j: Fraction(3**(m[j]-1), 1 << j) for j in range(1, n)}
    cortes = sorted([TERCIO, *base.values(), Fraction(1)])
    exige(len(set(cortes)) == n+1, h, cortes)
    tabla = {w: [] for w in anchos}
    for a, c in zip(cortes, cortes[1:]):
        g = [0]+[m[j]-(c <= base[j]) for j in range(1, n)]
        valores = [v for v, _ in optimos(b, h, g, datos)]
        if h <= literal:
            exige(por_visitas(b, h, g) == valores, h, g)
        for w in anchos:
            divide(tabla[w], a, c, valores, w*3**n)
    return b, tabla


def etiqueta(h, bits):
    return format(bits, '0'+str((1 << h)//4)+'x')


def verifica_rangos(h, datos, b, tabla, largo):
    """Volver a calcular el mejor principio desde el cero en cada largo ensayado."""
    m = minimos(b+largo+h)
    extremos = {w: [c for _, c, _ in celdas] for w, celdas in tabla.items()}
    tempranas = {w: [] for w in tabla}
    for i in range(b+largo+1):
        valores = [v for v, _ in optimos(i, h, m[:i+h], datos)]
        for w, celdas in tabla.items():
            bits = acepta(valores, w, 3**(i+h))
            if i < b:
                tempranas[w].append(bits)
                exige(any(bits & f == bits for _, _, f in celdas), i, h, w)
            else:
                t = fase(i-b, m)
                a, c, f = celdas[bisect_left(extremos[w], t)]
                exige(a < t <= c and f == bits, i, h, w, t, f, bits)
    return tempranas


def controles(h, b, w, celdas, tempranas):
    todos = {f for _, _, f in celdas}
    conjuntos = [f.bit_count() for f in todos]
    alguna = siempre = celdas[0][2]
    for f in todos:
        alguna |= f
        siempre &= f
    exige(celdas[0][0] == TERCIO and celdas[-1][1] == 1, h, w)
    return dict(final=h, perdida=w, ajustables=b, intervalos=len(celdas), tablas=len(todos),
                menor=min(conjuntos), mayor=max(conjuntos), posibles=alguna.bit_count(),
                fijos=siempre.bit_count(), nunca=2**h-alguna.bit_count(),
                tempranas_fuera=len(set(tempranas)-todos))


def plazo(r):
    """En un arco de razón r, certificado entero de R1714."""
    a = b = s = 1
    p = 0
    u, v = r.as_integer_ratio()
    exige(v < u <= 3*v, r)
    while True:
        izq = (1 << a)*3**s
        der = (1 << b)*3**p
        exige(a*s-b*p == 1 and izq*v >= der*u, a, p, b, s, r)
        if (1 << a)*v < u*3**p and 3**s*v < u*(1 << b):
            break
        if (1 << (a+b)) > 3**(s+p):
            a += b
            p += s
        else:
            b += a
            s += p
    exige(a*s-b*p == 1 and (1 << a) > 3**p and 3**s > 1 << b, r)
    exige(u*der <= v*izq, r)
    return (max(a, b) if u*der == v*izq else a+b), a, p, b, s


def sin_objetivo(intervalos, destino):
    restos = []
    for x, z in intervalos:
        for a, c in destino:
            if c <= x or a >= z:
                continue
            if x < a:
                restos.append((x, a))
            x = max(x, c)
        if x < z:
            restos.append((x, z))
    return restos


def directo(destino, hasta):
    """Borra cada vez las fases con éxito y propaga exactamente las restantes."""
    quedan = [(TERCIO, Fraction(1))]
    for j in range(1, hasta+1):
        nuevos = []
        for x, z in sin_objetivo(quedan, destino):
            if 2*x < 1:
                nuevos.append((2*x, min(2*z, 1)))
            if 2*z > 1:
                nuevos.append((max(TERCIO, Fraction(2*x, 3)), Fraction(2*z, 3)))
        if not nuevos:
            return j
        quedan = []
        for a, c in sorted(nuevos):
            if quedan and quedan[-1][1] == a:
                quedan[-1] = quedan[-1][0], c
            else:
                quedan.append((a, c))
    raise ArithmeticError((destino, hasta))


def plazo_comun(celdas, control):
    """Basta el mayor arco sin pegar los extremos. Se acredita también la necesidad."""
    grupos = {}
    for a, c, f in celdas:
        grupos.setdefault(f, []).append((a, c))
    cotas = [(max(c/a for a, c in u), f, u) for f, u in grupos.items()]
    unicas = [t for t in cotas if len(t[2]) == 1]
    base = min(unicas, default=(Fraction(3), None, []))
    unidad = base[0]
    inferior = plazo(unidad)[0]
    superior = plazo(min(cotas)[0])[0]
    exacto = inferior
    for razon, f, u in cotas:
        if superior <= control or (inferior < superior and razon < unidad):
            b = plazo(razon)[0]
            if b <= control or b > inferior:
                k = directo(u, b)
                if len(u) == 1:
                    exige(k == b, u, k, b)
                if k > exacto:
                    exacto, base = k, (razon, f, u)
    exige(inferior <= exacto <= superior, exacto, inferior, superior)
    return exacto, superior, base


def guarda(ruta, filas):
    with ruta.open("x", encoding="utf8", newline="") as f:
        t = csv.DictWriter(f, fieldnames=filas[0], lineterminator="\n")
        t.writeheader()
        t.writerows(filas)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--finales", type=int, required=True, help="mayor largo de final, desde dos")
    p.add_argument("--anchos", type=Fraction, nargs="+", required=True)
    p.add_argument("--enteros", type=int, required=True, help="hasta qué largo total alzar todos los orígenes")
    p.add_argument("--libres", type=int, required=True, help="hasta qué largo de final ensayar todos los principios cortos")
    p.add_argument("--fechas", type=int, required=True, help="último largo de guía inicial a comparar con el cálculo desde cero")
    p.add_argument("--directo", type=int, required=True, help="comprobar también por propagación hasta este plazo")
    p.add_argument("--salida", type=Path, required=True)
    op = p.parse_args()
    if op.finales < 2 or not 2 <= op.libres <= op.finales or op.enteros < 2 or min(op.anchos) < 0:
        p.error("revisar los largos y los anchos")
    if op.fechas < 0 or op.directo < 1:
        p.error("las fechas empiezan en cero y los plazos en uno")
    op.salida.mkdir(exist_ok=True)
    anchos = sorted(set(op.anchos))
    datos = {h: [muestra(x, h) for x in range(1 << h)] for h in range(2, op.finales+1)}
    por_enteros(datos, op.enteros)
    resumen, intervalos, antes = [], [], []
    for h, tabla in datos.items():
        b, mapas = celdas_para(h, tabla, anchos, op.libres)
        tempranas = verifica_rangos(h, tabla, b, mapas, op.fechas)
        for w, celdas in mapas.items():
            tiempos = tempranas[w]
            fila = controles(h, b, w, celdas, tiempos)
            k, tope, (_, f, arcos) = plazo_comun(celdas, op.directo)
            exige(f is not None, h, w)
            fila.update(plazo=k, cota_por_un_intervalo=tope, tabla_critica=etiqueta(h, f),
                        tramos_criticos=len(arcos))
            resumen.append(fila)
            for a, c, f in celdas:
                intervalos.append(dict(final=h, perdida=w, desde_excluido=a, hasta_incluido=c,
                                       cantidad=f.bit_count(), tabla=etiqueta(h, f)))
            for i, f in enumerate(tiempos):
                antes.append(dict(final=h, perdida=w, principio=i, cantidad=f.bit_count(),
                                  tabla=etiqueta(h, f), reaparece=int(any(t == f for _, _, t in celdas))))
        print("Final", h, "ajuste", b, "tablas acumuladas", len(intervalos))
    for nom, filas in (("finales", resumen), ("intervalos", intervalos), ("tempranas", antes)):
        guarda(op.salida / (nom + ".csv"), filas)


if __name__ == "__main__":
    main()
