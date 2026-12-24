"""Plazos mínimos del test ternario de R922, K=1.

Se verifica primero la llegada de cada entero usado a 2. Sobre los
caminos ya verificados se buscan los antepasados comunes por saltos
binarios. Un segundo control compara visitas literales de cada pareja
hasta la altura indicada por --literal.
"""

import argparse
from collections import Counter


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


class Caminos:
    def __init__(self, maximo):
        self.maximo = maximo
        self.falta = {2: 0}
        self.saltos = {2: ()}

    def registra(self, x):
        pila = []
        while x not in self.falta:
            if len(pila) >= self.maximo:
                raise ValueError(("no se verificó la llegada a 2 en el margen", pila[0]))
            pila.append(x)
            x = paso(x)
        while pila:
            v = pila.pop()
            self.falta[v] = self.falta[x] + 1
            if self.falta[v] > self.maximo:
                raise ValueError(("no se verificó la llegada a 2 en el margen", v))
            cadena = [x]
            for j in range(1, self.falta[v].bit_length()):
                cadena.append(self.saltos[cadena[-1]][j - 1])
            self.saltos[v] = tuple(cadena)
            x = v

    def pareja(self, a, b):
        """Primer ancestro común antes de 2 inclusive. Sólo 2 llega a 1 en un paso."""
        if self.falta[b] > self.falta[a]:
            a, b = b, a
        largo = self.falta[a]
        adelanto = largo - self.falta[b]
        while adelanto:
            j = adelanto.bit_length() - 1
            a = self.saltos[a][j]
            adelanto -= 2 ** j
        if a == b:
            return largo - self.falta[a]
        for j in reversed(range(len(self.saltos[b]))):
            if j >= len(self.saltos[b]):
                continue
            u, v = self.saltos[a][j], self.saltos[b][j]
            if u != v:
                a, b = u, v
        if paso(a) != paso(b):
            raise ValueError((a, b))
        return largo - self.falta[a] + 1


def literal(a, b, q):
    primeros = set()
    segundos = set()
    for i in range(q + 1):
        primeros.add(a)
        segundos.add(b)
        if a in segundos or b in primeros:
            return i
        a, b = paso(a), paso(b)
    raise ValueError(("plazo insuficiente", q))


def columna(d, x, caminos, contrasta):
    entradas = [x + j * d for j in range(4)]
    for y in entradas:
        caminos.registra(y)

    def cita(i, j):
        a, b = entradas[i], entradas[j]
        q = caminos.pareja(a, b)
        if contrasta and literal(a, b, q) != q:
            raise ValueError((a, b, q))
        return q

    return min(max(cita(0, 1), cita(2, 3)), max(cita(0, 2), cita(1, 3)),
               max(cita(0, 3), cita(1, 2)))


def resumen(d, tabla):
    """El número de columnas sin amarre es la cola estricta de los plazos."""
    n = sum(tabla.values())
    faltan = n
    for q in range(max(tabla) + 1):
        antes = faltan
        faltan -= tabla[q]
        if faltan ** 5 <= d ** 4:
            if q and antes ** 5 <= d ** 4:
                raise ValueError(("no es el mínimo", q))
            return n, max(tabla), q, antes if q else "-", faltan
    raise ValueError("no se alcanzó el plazo de la tabla")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, default=11, help="última altura incluida")
    parser.add_argument("--literal", type=int, default=7, help="cotejar las seis parejas")
    parser.add_argument("--maximo", type=int, default=640, help="máximo de pasos hasta el 2")
    opciones = parser.parse_args()
    if opciones.hasta < 3 or opciones.literal < 0 or opciones.maximo < 1:
        parser.error("se requieren hasta >= 3, literal >= 0 y maximo >= 1")
    caminos = Caminos(opciones.maximo)
    tablas = {}
    print("T par x/2 e impar (3x+1)/2, tiempo inicial cero, cuatro relojes independientes.")
    print("Unidades en 0 < x < D = 3^w. F^5 <= D^4. Contraste literal hasta", opciones.literal)
    print("Un nivel D. R922 con la incidencia externa para la equivalencia universal.")
    print("w D columnas q_todas q_admite F_antes F_admite")
    for w in range(1, opciones.hasta + 1):
        d = 3 ** w
        tabla = Counter(columna(d, x, caminos, w <= opciones.literal)
                        for x in range(1, d) if x % 3)
        if sum(tabla.values()) * 3 != 2 * d:
            raise ValueError(w)
        tablas[w] = tabla
        print(w, d, *resumen(d, tabla), flush=True)
    print("Dos niveles 3D y 9D. R922 sin hipótesis externa.")
    print("w D columnas q_todas q_admite F_antes F_admite")
    for w in range(1, opciones.hasta - 1):
        d = 3 ** w
        print(w, d, *resumen(d, tablas[w + 1] + tablas[w + 2]))
    print("enteros registrados", len(caminos.falta), "mayor tiempo hasta 2", max(caminos.falta.values()))


if __name__ == "__main__":
    main()
