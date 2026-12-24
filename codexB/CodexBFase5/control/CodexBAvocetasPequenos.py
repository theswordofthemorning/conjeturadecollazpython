"""Cierres para los orígenes pequeños por tres procedimientos independientes."""

import argparse
import csv
from pathlib import Path


CORTES = ("noveno", "octavo", "dos_novenos")


def exige(v, *datos):
    if not v:
        raise ValueError(datos)


def nueva():
    return {c: [0, None] for c in CORTES}


def agrega(fila, condiciones, n, h):
    if n <= 1:
        n += 1 << h
    for c, vale in zip(CORTES, condiciones, strict=True):
        if vale:
            f = fila[c]
            f[0] += 1
            if f[1] is None or n < f[1]:
                f[1] = n


def por_visitas(hasta):
    """Alzar el origen un bit en cada paso y podar con la pérdida de los prefijos."""
    pot = [3**i for i in range(hasta+1)]
    presentes = [(0, 0, 0, 0)]
    guia = m = 0
    resultado = {}
    for i in range(hasta):
        h = i + 1
        dos = 1 << i
        fila = nueva()
        proximos = []
        paso = int(2*dos > pot[m])
        for x, z, w, previo in presentes:
            potencia = pot[w]
            escala = pot[w-m]
            parcial = previo + dos * (escala - 1)
            base = (3*guia + dos) * escala - 3*(dos*z - potencia*x)
            sigue = 9*parcial <= 8*potencia
            for bit in (0, 1):
                subir = (z & 1) != bit
                n = x + (dos if subir else 0)
                if h >= 2:
                    delta = base - bit*dos
                    exige(delta >= 0, h, x, z, bit)
                    if 3*delta <= 2*potencia:
                        agrega(fila, (3*delta <= potencia, 8*delta < 3*potencia, True), n, h)
                if sigue and w+bit >= m+paso:
                    y = z + (potencia if subir else 0)
                    y = (3*y+1)//2 if bit else y//2
                    proximos.append((n, y, w+bit, 3*parcial if bit else parcial))
        if h >= 2:
            resultado[h] = fila
        presentes = proximos
        if paso:
            guia = 3*guia + dos
            m += 1
    return resultado


def por_fichas(hasta):
    """Las tres fichas, los dos últimos dígitos y la congruencia del sumando."""
    p = [1]
    m = [0]
    for i in range(1, hasta+1):
        p.append(p[-1]*3)
        m.append(m[-1] + (p[m[-1]] < 2**i))
    resultado = {}
    estados = [(0, 0, 0)]
    ideal = 0
    for d in range(hasta-1):
        h = d+2
        modulo = 2**h
        alto = pow(p[h], -1, modulo)
        paso = m[d+1]-m[d]
        if paso:
            ideal = 3*ideal + 2**d
        objetivo = (3*ideal + 2**(d+1))*p[h-m[d+1]-1]
        salida = []
        fila = nueva()
        for w, e, total in estados:
            for v, f in ((w, e), (w+1, 3*e+2**d)):
                if v < m[d+1]:
                    continue
                pago = total + ((2-paso) if v > m[d+1] else 0)
                if pago <= 3:
                    salida.append((v, f, pago))
                for valor in (f*p[h-v], (3*f+2**(d+1))*p[h-v-1]):
                    dif = objetivo - valor
                    exige(dif >= 0, d, w, e, v, f)
                    if 9*dif <= 2*p[h]:
                        n = (-alto*valor) % modulo
                        agrega(fila, (9*dif <= p[h], 8*dif < p[h], True), n, h)
        estados = salida
        resultado[h] = fila
    return resultado


def por_enteros(h):
    """Todos los restos, evaluando las visitas de T desde el principio."""
    valores = []
    for x in range(1 << h):
        y, w = x, 0
        for i in range(h):
            if 3**w < 2**i:
                break
            if y % 2:
                w += 1
                y = (3*y+1)//2
            else:
                y //= 2
        else:
            valores.append((x, (2**h*y-3**w*x)*3**(h-w)))
    maximo = max(z for _, z in valores)
    fila = nueva()
    for x, z in valores:
        d = maximo-z
        agrega(fila, (9*d <= 3**h, 8*d < 3**h, 9*d <= 2*3**h), x, h)
    return fila


def verifica_testigo(x, h, c):
    y, w, m, g = x, 0, 0, 0
    for i in range(h):
        exige(2**i <= 3**w, x, h, i)
        if i+1 == h or 2**(i+1) > 3**m:
            m += 1
            g = 3*g+2**i
        if y % 2:
            w += 1
            y = (3*y+1)//2
        else:
            y //= 2
    dif = g*3**(h-m) - (2**h*y-3**w*x)*3**(h-w)
    exige(dif >= 0 and dict(noveno=9*dif <= 3**h, octavo=8*dif < 3**h,
                           dos_novenos=9*dif <= 2*3**h)[c], x, h, c)


def filas(tabla, bits, verificar):
    for d in bits:
        for c in CORTES:
            k = 1 if c == "noveno" else 2
            ultimo = k*(2*d+6)+1
            exige(d >= 8*k+2 and ultimo <= max(tabla), d, k, ultimo)
            posibles = [h for h in range(2, ultimo+1) if tabla[h][c][1] <= 2**d]
            h = max(posibles)
            cantidad, n = tabla[h][c]
            if verificar:
                verifica_testigo(n, h, c)
            hasta = min((tabla[j][c][1] for j in range(h+1, ultimo+1)), default=None)
            exige(hasta is None or 2**d < hasta, d, h, hasta)
            yield dict(bits=d, franja=c, examen_hasta=ultimo, ultima=h, origen=n,
                       clases_en_ultima=cantidad, minimo_despues_hasta_corte=hasta)


def guarda(ruta, datos):
    with ruta.open("x", encoding="utf8", newline="") as f:
        tabla = csv.DictWriter(f, fieldnames=datos[0], lineterminator="\n")
        tabla.writeheader()
        tabla.writerows(datos)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits", nargs="+", type=int, required=True)
    p.add_argument("--literal", type=int, required=True, help="todos los restos hasta ese largo")
    p.add_argument("--salida", type=Path, required=True)
    op = p.parse_args()
    if min(op.bits) < 18 or not 2 <= op.literal <= 4*max(op.bits)+13:
        p.error("se requieren al menos 18 bits y largo literal entre dos y el corte")
    hasta = 4*max(op.bits) + 13
    a = por_visitas(hasta)
    b = por_fichas(hasta)
    for h in range(2, hasta+1):
        exige(a[h] == b[h], h, a[h], b[h])
        if h <= op.literal:
            exige(a[h] == por_enteros(h), h, "control literal", a[h])
    op.salida.mkdir(exist_ok=True)
    datos = [dict(largo=h, franja=c, clases=n, minimo=z)
             for h, fila in a.items() for c, (n, z) in fila.items()]
    guarda(op.salida / "minimos.csv", datos)
    guarda(op.salida / "cierres.csv", list(filas(a, sorted(set(op.bits)), True)))


if __name__ == "__main__":
    main()
