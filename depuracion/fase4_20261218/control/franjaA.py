"""Cuenta de franjas por polinomios exactos y elección de cortes de altura."""
from argparse import ArgumentParser
from csv import writer
from functools import lru_cache
from pathlib import Path


def pisos(h):
    tabla = [0]
    w, tres = 0, 3
    for i in range(1, 2*h+3):
        if tres.bit_length() <= i:
            w += 1
            tres *= 3
        tabla.append(w)
    return tabla


def fronteras(h, p, j, u):
    # Coeficientes por peso, cada uno menor que 2^(j+1).
    # La posición cero es el mínimo aún permitido en la fila.
    n = j+1
    v, base = 1, 0
    for i in range(1, j+1):
        minimo = p[i-u]+1 if i >= u else 0
        maximo = min(i, p[i+h-j+1])
        v += v << n
        if minimo != base:
            v >>= n
            base = minimo
        if maximo < i:
            v &= (1 << (n*(maximo-minimo+1)))-1
    top = min(j, p[h+1])
    valores = [0]*(top-base+2)
    mascara = (1 << n)-1
    for i in range(top-base+1):
        valores[i] = v & mascara
        v >>= n
    assert v == 0 and sum(valores) <= 2**j
    for i in range(len(valores)-2, -1, -1):
        valores[i] += valores[i+1]
    return base, valores


def anterior(h, p):
    # La suma de C176 con q=floor(h log_3 2). Se lee por sumas
    # de colas, con barrera superior y sin barrera inferior.
    q = p[h]
    valor = 4*h*h+h
    for t in range(h):
        j = h-t
        base, extremos = fronteras(h, p, j, j+1)
        assert base == 0
        valor += sum(extremos[max(0, q-t):]) + max(0, t-q)*extremos[0]
    return valor


def calcular(h, saltos, final, ahorro):
    p = pisos(h)
    viejo = anterior(h, p)
    valores = [[2**i-1 for i in range(h+1)] for _ in range(2)]
    testigos = [[(0, 0, 0) for _ in range(h+1)] for _ in range(2)]

    @lru_cache(maxsize=None)
    def fila(j, u):
        return fronteras(h, p, j, u)

    for nivel in range(max(1, h-ahorro), h+1):
        for k in saltos:
            if k > nivel:
                continue
            limites = [nivel*(v[nivel-k]+b) for b, v in enumerate(valores)]
            activos = [d for d in range(1, min(k, final)+1)
                       if any(limites[b]+v[nivel-d] < v[nivel]
                              for b, v in enumerate(valores))]
            if not activos:
                continue
            sumas = {d: 0 for d in activos}
            for t in range(k):
                base, cuentas = fila(nivel-t, k-t)
                for d in activos:
                    minimo = p[nivel+t-d]+1-t-base
                    indice = min(len(cuentas)-1, max(0, minimo))
                    sumas[d] += cuentas[indice]
                if all(limites[b]+v[nivel-d]+sumas[d] >= v[nivel]
                       for b, v in enumerate(valores) for d in activos):
                    break
            for b, v in enumerate(valores):
                for d in activos:
                    alto = limites[b]+v[nivel-d]+sumas[d]
                    if alto < v[nivel]:
                        v[nivel] = alto
                        testigos[b][nivel] = k, d, sumas[d]
        # El origen menor que dos a la altura nivel-k es el último
        # que puede pedir esa fila. Liberar la memoria por lotes.
        if nivel % 256 == 0 and fila.cache_info().currsize > 10000:
            fila.cache_clear()

    salida = []
    for b, v in enumerate(valores):
        marcados, pila = set(), [h]
        while pila:
            i = pila.pop()
            if i in marcados:
                continue
            marcados.add(i)
            k, d, total = testigos[b][i]
            if k:
                pila.extend((i-k, i-d))
            salida.append((h, b, i, k, d, total, v[i]))
    return sorted(salida), (h, p[h], viejo, valores[0][-1], valores[1][-1])


def programa(args):
    assert args.paso > 0 and 1 <= args.minimo <= args.maximo
    assert args.final >= 1 and args.ahorro >= 1
    assert sorted(set(args.techos)) == args.techos and min(args.techos) >= 1
    saltos = range(args.minimo, args.maximo+1, args.paso)
    with args.testigos.open('w', encoding='utf-8', newline='') as f, \
            args.salida.open('w', encoding='utf-8', newline='') as g:
        casos = writer(f, lineterminator='\n')
        resumen = writer(g, lineterminator='\n')
        casos.writerow('h cortes nivel salto final palabras cota'.split())
        resumen.writerow('h q anterior union_ciclos tramo'.split())
        for h in args.techos:
            datos, totales = calcular(h, saltos, args.final, args.ahorro)
            casos.writerows(datos)
            resumen.writerow(totales)
            print(h, len(datos), 'filas', 'razón por millón',
                  totales[2]*10**6//totales[4], flush=True)
            f.flush()
            g.flush()


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--techos', type=int, nargs='+', required=True)
    for campo in ('minimo', 'maximo', 'paso', 'final', 'ahorro'):
        p.add_argument('--'+campo, type=int, required=True)
    for campo in ('testigos', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    programa(p.parse_args())
