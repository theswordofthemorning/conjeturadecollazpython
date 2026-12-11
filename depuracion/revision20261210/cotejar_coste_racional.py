"""Certifica el mínimo de la pendiente junto a una referencia racional positiva."""
import argparse
from fractions import Fraction
from math import gcd

from cotejar_coste_de_confluencia import llegada_negativa
from cotejar_una_progresion_suficiente import paso


def paso_escalado(x, q):
    return (3*x+q)//2 if x % 2 else x//2


def contraste_por_fuente(r, q, plazo):
    """Recorre cada múltiplo de tres y decide el corte por división directa."""
    mejor = None
    for a in range(3, 64*(r+q), 3):
        b, t, s, prefijo = a, 0, 0, 0
        vistos = set()
        while (b, min(t, 3)) not in vistos:
            if t > plazo:
                raise ValueError(f'Falta cerrar la fuente de contraste {a}.')
            vistos.add((b, min(t, 3)))
            if b >= r:
                extremo, v = r+q, 0
                while extremo < b+q:
                    extremo *= 3
                    v += 1
                d, resto = divmod(extremo-b, q)
                if not resto and 1 <= d <= 1 << v:
                    final = llegada_negativa(d, v)
                    if final is not None and (prefijo | (final[1] << min(t, 3))) % 8 == 3:
                        g = Fraction((1 << t)*3**v, 3**s)
                        fila = (g, a, t+final[0], final[0], b, -d, v)
                        if g <= 64 and (mejor is None or fila < mejor):
                            mejor = fila
            if t < 3:
                prefijo |= (b % 2) << t
                if (prefijo-3) % (1 << (t+1)):
                    break
            s += b % 2
            b = paso_escalado(b, q)
            t += 1
    return mejor


class Cortes:
    """Enumera las magnitudes que llegan a −1 por su número de pasos pares."""

    def __init__(self, r, q):
        self.r = r
        self.q = q
        self.grado = 0
        self.potencia = r+q
        self.negativas = {1}
        self.sitios = {r: (1, 0, 0, 7)}
        self.siguiente = 3*(r+q) - 2*q

    def ampliar(self, techo):
        while self.siguiente <= techo:
            nuevas = set()
            for previa in self.negativas:
                d = 2*previa
                nuevas.add(d)
                while d > 1 and d % 3 == 1:
                    d = (2*d+1)//3
                    nuevas.add(d)
            self.grado += 1
            self.potencia *= 3
            self.negativas = nuevas
            for d in nuevas:
                reloj, prefijo = llegada_negativa(d, self.grado)
                b = self.potencia - self.q*d
                assert b not in self.sitios
                self.sitios[b] = (d, self.grado, reloj, prefijo)
            self.siguiente = 3*self.potencia - self.q*(1 << (self.grado+1))


def certificar(r, q, plazo, memoria, libre):
    if min(r, q) < 1 or gcd(r, q) != 1 or (r*q) % 3 == 0 or q % 2 == 0:
        raise ValueError('Se requiere una fracción reducida positiva, q impar y rq coprimo con tres.')
    cota = 2 if libre else 64
    tope = cota*(r+q)
    cortes = Cortes(r, q)
    cortes.ampliar((9*tope+5*q)//4+1)
    marcas = bytearray(min(tope+1, memoria))
    visitas = {}

    def registrar(a, t, s, b, letras):
        d, v, j, sufijo = cortes.sitios[b]
        if not libre and (letras | (sufijo << min(3, t))) % 8 != 3:
            return
        coste = Fraction((1 << t)*3**v, 3**s)
        if coste <= cota:
            fila = coste, a, t+j, j, b, -d, v
            clave = coste, a
            if clave not in visitas or fila < visitas[clave]:
                visitas[clave] = fila
        return coste

    def alcanza(x):
        camino = set()
        while True:
            if x < len(marcas) and marcas[x]:
                marca = marcas[x]
                break
            if x >= cortes.siguiente:
                cortes.ampliar(x)
            if x in cortes.sitios:
                marca = 2
                break
            if x in camino:
                marca = 1
                break
            if len(camino) >= plazo:
                raise ValueError(f'Falta cerrar la órbita escalada del sitio {x}.')
            camino.add(x)
            x = paso_escalado(x, q)
        for y in camino:
            if y < len(marcas):
                marcas[y] = marca
        return marca == 2

    entradas = range(1, (q+2)//3, 2)
    for d in entradas:
        if 3*d < q and alcanza((q-3*d)//2):
            raise ValueError(f'Un origen negativo podría pasar por −{d} y alcanzar un corte.')

    origenes = range(1, tope)
    if not libre:
        # Para t<3 se invierten los t pasos impares obligados desde cada corte.
        for b in list(cortes.sitios):
            a = b
            for t in range(3):
                if 0 < a < tope and a % 3 == 0:
                    registrar(a, t, t, b, (1 << t)-1)
                a, resto = divmod(2*a-q, 3)
                if resto or a <= 0 or a % 2 == 0:
                    break
        origenes = range(3*q % 24, tope, 24)
    fuentes = aciertos = cortes_ciclicos = 0
    for a in origenes:
        fuentes += 1
        b = a if libre else (9*a+5*q)//8
        if not alcanza(b):
            continue
        aciertos += 1
        vistos = {}
        t, s = (0, 0) if libre else (3, 2)
        while b not in vistos:
            if b < len(marcas) and marcas[b] == 1:
                break
            if t > plazo:
                raise ValueError(f'Falta certificar desde el origen {a} en el paso {t}.')
            vistos[b] = (t, s)
            if b >= cortes.siguiente:
                cortes.ampliar(b)
            if b in cortes.sitios:
                registrar(a, t, s, b, 3)
            s += b % 2
            b = paso_escalado(b, q)
            t += 1
        if libre and b in vistos:
            inicial, peso = vistos[b]
            longitud, impares = t-inicial, s-peso
            assert (1 << longitud) > 3**impares
            for sitio, (tiempo, cuenta) in vistos.items():
                if tiempo < inicial or sitio not in cortes.sitios:
                    continue
                cortes_ciclicos += 1
                while True:
                    tiempo += longitud
                    cuenta += impares
                    if registrar(a, tiempo, cuenta, sitio, 0) > cota:
                        break
    if not visitas:
        raise ValueError('La referencia no dio una visita con el presupuesto elegido.')
    filas = sorted(visitas.values())
    dominio = 'sin restricción' if libre else 'con prefijo OOE'
    print(f'Referencia {r}/{q}: {len(entradas)} posibles entradas desde negativos, '
          f'{fuentes} fuentes {dominio}, {aciertos} llegan a un corte desde el prefijo.')
    for fila in (filas if libre else filas[:1]):
        print('Visita (pendiente, numerador de origen, h, j, corte, firmado, pares):',
              tuple(map(str, fila)))
    if libre:
        print(f'Cortes en ciclos de los caminos examinados: {cortes_ciclicos}.')
    return filas


def cotejo_fisico(r, q, fila, margen, techo_arbol, libres=None):
    g, numerador, h, j, _, _, _ = fila
    H, D = max(j, 2)+margen, max(h, 8)+margen
    binario, ternario = 1 << (H+3), 3**(D+1)
    k = (r+q)*pow(binario*q, -1, ternario) % ternario
    x = binario*(k+ternario)-1
    periodo = binario*ternario
    suelo = ((r+q)*((1 << D)+1)+q-1)//q
    if x < suelo:
        x += ((suelo-x+periodo-1)//periodo)*periodo
    fuente = (numerador+g*(q*x-r))/q
    assert fuente.denominator == 1 and fuente.numerator % 24 == 3
    y, z = x, fuente.numerator
    for _ in range(j):
        y = paso(y)
    for _ in range(h):
        z = paso(z)
    assert y == z
    if D > techo_arbol:
        print(f'Encuentro físico directo comprobado. Árbol de profundidad {D} fuera del tope {techo_arbol}.')
        return
    minimo = None
    pequenos = set()
    y = x
    for _ in range(H+1):
        nivel = {y}
        for i in range(D+1):
            for n in nivel:
                if n % 24 == 3 and (minimo is None or n < minimo):
                    minimo = n
                if n <= 2*x:
                    pequenos.add(n)
            if i < D:
                nivel = {2*n for n in nivel} | {(2*n-1)//3 for n in nivel if n % 3 == 2}
        y = paso(y)
    assert minimo == fuente
    print(f'Árbol físico completo en H={H}, D={D}, x={x}. Menor origen={minimo}.')
    if libres is not None:
        valores = {(a+g*(q*x-r))/q for g, a, *_ in libres} | {Fraction(3*x+1, 2)}
        sitios = {x}
        y = x
        for _ in range(H):
            y = paso(y)
            sitios.add(y)
        esperados = set()
        for v in valores:
            if v.denominator != 1 or not 0 < v <= 2*x:
                continue
            y = int(v)
            for _ in range(D+1):
                if y in sitios:
                    esperados.add(int(v))
                    break
                y = paso(y)
        assert pequenos == esperados
        print(f'Orígenes físicos hasta 2x: {sorted(pequenos)}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fracciones', nargs='+', required=True, help='Referencias r/q.')
    ap.add_argument('--pasos', type=int, required=True)
    ap.add_argument('--memoria', type=int, required=True, help='Número máximo de marcas de un byte.')
    ap.add_argument('--margen', type=int, required=True)
    ap.add_argument('--arbol-hasta', type=int, required=True)
    ap.add_argument('--libres', nargs='*', default=[], help='Fracciones que se cotejan además hasta 2x.')
    ap.add_argument('--contrastar', nargs='*', default=[], help='Referencias pequeñas para el recorrido sin memoria compartida.')
    args = ap.parse_args()
    if args.pasos < 3 or min(args.memoria, args.margen, args.arbol_hasta) < 0:
        ap.error('Se requieren al menos tres pasos y presupuestos no negativos.')
    if (set(args.libres) | set(args.contrastar)) - set(args.fracciones):
        ap.error('Las referencias adicionales deben figurar también en --fracciones.')
    for entrada in args.fracciones:
        r, q = map(int, entrada.split('/'))
        filas = certificar(r, q, args.pasos, args.memoria, libre=False)
        if entrada in args.contrastar:
            assert filas[0] == contraste_por_fuente(r, q, args.pasos)
            print(f'Óptimo íntegro cotejado por fuente y división directa en {r}/{q}.')
        libres = certificar(r, q, args.pasos, args.memoria, libre=True) if entrada in args.libres else None
        cotejo_fisico(r, q, filas[0], args.margen, args.arbol_hasta, libres)
