"""Calcular la energía exacta con clases de ganancia no dominadas."""
import argparse
from fractions import Fraction as Q

from control_regreso_total import exigir


def anterior(tabla, r, y, h):
    # Una clase más gruesa cubre todos los enteros de la nueva.
    for s in range(r, -1, -1):
        fecha = tabla[s].get(y)
        if fecha is not None and fecha <= h:
            return s, fecha
        if s:
            y %= 3**(s-1)
    raise ArithmeticError((r, y, h))


def construir(h):
    tabla = [{0: 0}]+[{} for _ in range(h)]
    activos = [[0]]
    for j in range(1, h+1):
        siguientes = []
        for r in range(j+1):
            m = 3**r
            lista = []
            siguientes.append(lista)
            if m <= 2**j:
                continue
            clases = tabla[r]
            for impar in (0, 1):
                if not 0 <= r-impar < j:
                    continue
                for x in activos[r-impar]:
                    z = 3*x+1 if impar else x
                    y = (z+(z % 2)*m)//2
                    if y in clases:
                        continue
                    s, i = anterior(tabla, r-1, y % (m//3), j-1)
                    if 2**(j-i) >= 3**(r-s):
                        continue
                    clases[y] = j
                    lista.append(y)
        activos = siguientes
        print('longitud', j, 'nuevas', sum(map(len, activos)),
              'acumuladas', sum(map(len, tabla)), flush=True)
    return tabla


def energias(tabla):
    h = len(tabla)-1
    # Cada clase da la diferencia con su antecesora más cercana
    # incorporada a ese plazo. Se agrupan intervalos contiguos de plazos.
    escala = 12**h
    cambios = [0]*(h+2)
    cambios[0] = escala
    for r in range(1, h+1):
        m = 3**r
        factor = escala//m
        for y, j in tabla[r].items():
            fin = h+1
            s, z = r, y
            while fin > j:
                s, i = anterior(tabla, s-1, z % (3**(s-1)), fin-1)
                z %= 3**s
                inicio = max(j, i)
                aporte = m*m*factor//4**j - 9**s*factor//4**i
                exigir(aporte > 0, (r, y, j, s, i))
                cambios[inicio] += aporte
                cambios[fin] -= aporte
                fin = inicio
    return [Q(v, escala) for v in cambios[:h+1]]


def directa(h):
    ultimos = [1]
    energia = Q(1)
    salida = [energia]
    for j in range(1, h+1):
        valores = []
        for y in range(3**j):
            a = ultimos[2*y % len(ultimos)]
            b = 3*ultimos[(2*y-1)//3 % len(ultimos)] if y % 3 == 2 else 0
            valores.append(max(2**j, a, b))
        actual = Q(sum(v*v for v in valores), 12**j)
        salida.append(actual-energia)
        energia = actual
        ultimos = valores
    return salida


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--altura', type=int, required=True)
    p.add_argument('--directo', type=int, required=True)
    a = p.parse_args()
    exigir(0 <= a.directo <= a.altura, vars(a))
    tabla = construir(a.altura)
    diferencias = energias(tabla)
    exigir(diferencias[:a.directo+1] == directa(a.directo), diferencias[:a.directo+1])
    if a.altura >= 10:
        exigir(diferencias[10] == Q(11489579, 63700992), diferencias[10])
    z = Q(11, 43)
    inferior = sum(z**(2*i+1)/(2*i+1) for i in range(12))
    print('h incremento techo_c_por_10^10_redondeado_arriba')
    for j, valor in enumerate(diferencias[1:], 1):
        exigir(0 < valor <= diferencias[j-1], (j, valor))
        print(j, valor, int(10**10*valor/inferior)+1)


if __name__ == '__main__':
    main()
