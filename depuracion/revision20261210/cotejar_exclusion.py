"""Construye y coteja citas exclusivas mediante elecciones binarias reproducibles."""
import argparse
from math import isqrt
from random import Random

from construir_visita_cuarto import construir, etiqueta, paso


class Clase:
    """Sitios y pesos de m, m−4 y m−1 en una clase módulo 2^j."""

    def __init__(self, m, j):
        self.m = m % 2**j
        self.j = j
        datos = [etiqueta(self.m-d, j) for d in (0, 4, 1)]
        self.x = [x for x, _ in datos]
        self.s = [s for _, s in datos]
        self.p = [3**s for s in self.s]

    def elegir(self, indice, bit):
        if self.x[indice] % 2 != bit:
            self.m += 1 << self.j
            self.x = [x+p for x, p in zip(self.x, self.p)]
        for i, x in enumerate(self.x):
            if x % 2:
                self.s[i] += 1
                self.p[i] *= 3
            self.x[i] = paso(x)
        self.j += 1


def enfriar(distancia):
    if distancia <= 1:
        return 0
    cuadrado = distancia**2
    bajo, alto = 0, 1
    while 4**alto < 3**alto*cuadrado:
        alto *= 2
    while bajo+1 < alto:
        mitad = (bajo+alto)//2
        if 4**mitad >= 3**mitad*cuadrado:
            alto = mitad
        else:
            bajo = mitad
    return alto


def primera_cita(m, plazo):
    x = [m, m-4, m-1]
    s = [0, 0, 0]
    for i in range(1, plazo+1):
        s = [w+n%2 for n, w in zip(x, s)]
        x = [paso(n) for n in x]
        if 3**s[0] < 2**i:
            return None
        if x[0] == x[1] and s[0] == s[1]:
            return i, s[2]-s[0]
    raise ValueError("El cierre no produjo una cita equilibrada.")


def preparar(t, sector, azar):
    if t == 12:
        from repetir_cita import clase_12

        m, j, _, _ = clase_12(sector, 48 if sector == 3 else 80)
        assert 3**etiqueta(m, j-1)[1] > 256*2**(j-1)
        return Clase(m, j-1), etiqueta(m-1, j)[1]-etiqueta(m, j)[1]
    u = next(u for u in (1, 3, 5, 7) if 3**(t-2)*u % 8 == sector)
    inicio = (u << t)-1
    base = t+3
    clase = Clase(inicio, base)
    modelo = -2 if sector == 3 else -1
    for _ in range(isqrt(isqrt((t//3)**3))):
        clase.elegir(2, modelo % 2)
        modelo = paso(modelo)
    if clase.s[0] < clase.s[1]:
        return None
    while clase.s[0] > clase.s[1]:
        discordia = (clase.x[0]-clase.x[1]) % 2
        clase.elegir(1, 1 if discordia else azar.randrange(2))
    for _ in range(enfriar(abs(clase.x[0]-clase.x[1]))):
        clase.elegir(0, azar.randrange(2))
    h = clase.j-base
    r = (clase.m-inicio) >> base
    m, j, *_ = construir(t, sector, h, r)
    resultado = primera_cita(m, j)
    if resultado is None or resultado[1] < 5:
        return None
    j, ventaja = resultado
    if 3**etiqueta(m, j-1)[1] < 256 * 2**(j-1):
        return None
    return Clase(m, j-1), ventaja


def retardar(clase, vueltas, fecha):
    bajo = 0 if clase.s[0] < clase.s[1] else 1
    alto = 1-bajo
    assert clase.s[alto] == clase.s[bajo]+1 and clase.x[alto] == 3*clase.x[bajo]+1
    # La clase 12 módulo 16 lleva (12,37) a (8,7) con pesos igualados.
    modelo = 12
    for _ in range(4):
        clase.elegir(bajo, modelo % 2)
        modelo = paso(modelo)
    bajo = 0 if clase.x[0] < clase.x[1] else 1
    assert clase.s[0] == clase.s[1] and clase.x[1-bajo] == clase.x[bajo]+1
    ventaja = clase.s[2]-clase.s[bajo]
    if ventaja < 1:
        return None
    razon = 3**ventaja
    modelo = max((-2, -3), key=lambda a: abs(clase.x[2]+razon*(a-clase.x[bajo])))
    z = clase.x[2]+razon*(modelo-clase.x[bajo])
    if abs(z) <= 2**(ventaja+6):
        return None
    p = clase.j
    espera = 3+vueltas if fecha is None else fecha-p-2
    if espera < 3:
        return None
    for _ in range(espera):
        clase.elegir(bajo, modelo % 2)
        z = paso(z)
        modelo = paso(modelo)
    q, w = clase.s[bajo], clase.s[2]
    if q-1 <= w <= q+1:
        assert abs(z) > 8
    # El menor peso del par corresponde al que entró como menor valor.
    assert clase.x[1-bajo] == 3*clase.x[bajo]+2
    clase.elegir(bajo, 0)
    clase.elegir(bajo, 1)
    j = clase.j
    assert clase.s[0] == clase.s[1] and clase.x[0] == clase.x[1]
    assert (clase.x[0], clase.s[0]) != (clase.x[2], clase.s[2])
    while clase.p[0] >= 2**clase.j:
        peligro = clase.s[0] == clase.s[2]+1 and clase.x[0] == 3*clase.x[2]+1
        clase.elegir(0, int(peligro))
        assert (clase.x[0], clase.s[0]) != (clase.x[2], clase.s[2])
    return j, clase.j, p


def cotejar_orbitas(m, j, descenso):
    # Mapa clásico, tomando la división adicional tras cada 3n+1.
    sitios = [m-i for i in range(5)]
    pesos = [0]*5
    primera = None
    potencia_tres, potencia_dos = 1, 1
    for k in range(1, descenso+1):
        for i, x in enumerate(sitios):
            if x & 1:
                sitios[i] = 3*x+1
                pesos[i] += 1
                if i == 0:
                    potencia_tres *= 3
            sitios[i] //= 2
        potencia_dos *= 2
        assert (potencia_tres < potencia_dos) == (k == descenso)
        assert (sitios[0] < m) == (k == descenso)
        if k < descenso:
            for i in (1, 2, 3):
                assert (sitios[i], pesos[i]) != (sitios[0], pesos[0])
            if primera is None and (sitios[4], pesos[4]) == (sitios[0], pesos[0]):
                primera = k
    assert primera == j


def comprobar(t, sector, semilla, vueltas, fecha, intentos):
    azar = Random(semilla)
    for intento in range(1, intentos+1):
        previo = preparar(t, sector, azar)
        if previo is None:
            continue
        clase, _ = previo
        resultado = retardar(clase, vueltas, fecha)
        if resultado is None:
            continue
        j, descenso, p = resultado
        assert fecha is None or j == fecha
        assert descenso <= 4*j+4
        if j >= 128*t and p+2 <= 13*t:
            assert 2*(descenso-j) >= j
        cotejar_orbitas(clase.m, j, descenso)
        print(f"t={t} sector={sector} intento={intento} pareja={p} "
              f"primera cita={j} descenso={descenso} espera={j-p-2}")
        return
    raise ValueError(f"Sin certificado con este presupuesto para t={t}, sector={sector}.")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--rampas", nargs="+", required=True, type=int)
    opciones.add_argument("--semilla", required=True, type=int)
    demora = opciones.add_mutually_exclusive_group(required=True)
    demora.add_argument("--vueltas", type=int, help="Pasos adicionales tras los tres mínimos.")
    demora.add_argument("--fecha", type=int, help="Fecha absoluta de la primera cita.")
    opciones.add_argument("--intentos", required=True, type=int)
    args = opciones.parse_args()
    if min(args.rampas) < 3 or (args.vueltas or 0) < 0 or args.intentos < 1:
        opciones.error("Se requiere t≥3, vueltas≥0 e intentos≥1.")
    for t in args.rampas:
        for sector in (3, 7):
            comprobar(t, sector, args.semilla, args.vueltas, args.fecha, args.intentos)
