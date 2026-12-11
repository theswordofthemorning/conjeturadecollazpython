"""Fecha la primera mejora posible al dejar abiertos los trits posteriores a M."""
import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from cotejar_una_progresion_suficiente import paso


@cache
def potencia(m):
    return 3**m


def ultimos_dos(y):
    """Dos inversiones impares, con el mínimo de pares para cada prefijo final."""
    mejores = {}
    for d in range(7):
        z, resto = divmod((y << (d+1))-1, 3)
        if resto or z % 3 == 0:
            continue
        for f in range(3):
            if ((z << (f+1))-1) % 3:
                continue
            palabra = 'E'*d+'O'+'E'*f+'O'
            inicio = ('OOO'+palabra)[-3:][::-1]
            tipo = 'OE' if inicio.startswith('OE') else inicio
            if tipo not in mejores or len(palabra) < len(mejores[tipo]):
                mejores[tipo] = palabra
    return mejores


def caminos_de_frontera(m, y):
    origen = (m, y % potencia(m))
    distancias = {origen: 0}
    padres = {}
    cola = deque([(0, origen)])
    ultimos = {}
    while cola:
        coste, estado = cola.popleft()
        if distancias[estado] != coste:
            continue
        k, z = estado
        if k == 2:
            ultimos[z] = estado
            if len(ultimos) == 6:
                break
            continue
        par = (k, (2*z) % potencia(k))
        if distancias.get(par, coste+2) > coste+1:
            distancias[par] = coste+1
            padres[par] = estado, 'E'
            cola.append((coste+1, par))
        u, resto = divmod(2*z-1, 3)
        impar = (k-1, u % potencia(k-1))
        if not resto and u % 3 and distancias.get(impar, coste+1) > coste:
            distancias[impar] = coste
            padres[impar] = estado, 'O'
            cola.appendleft((coste, impar))
    mejores = {}
    for z, estado in ultimos.items():
        letras = []
        while estado != origen:
            estado, letra = padres[estado]
            letras.append(letra)
        prefijo = ''.join(reversed(letras))
        for tipo, final in ultimos_dos(z).items():
            palabra = prefijo+final
            if tipo not in mejores or len(palabra) < len(mejores[tipo]):
                mejores[tipo] = palabra
    return mejores


@dataclass(frozen=True)
class Cita:
    j: int
    frontera: str
    cola: str

    @property
    def h(self):
        return len(self.frontera)+len(self.cola)


def opciones(M, e, tipo, objetivo):
    if objetivo != 64:
        k = 0
        while (1 << (M+e+k)) >= objetivo*potencia(M+k):
            k += 1
        return ['O'*k]
    colas = []
    if tipo == 'OOE' and (1 << (M+e)) < 64*potencia(M):
        colas.append('')
    if tipo == 'OE' and (1 << (M+e+1)) < 64*potencia(M+1):
        colas.append('O')
    k = 3
    while (1 << (M+e+k)) >= 64*potencia(M+k-1):
        k += 1
    return colas + ['O'*(k-3)+'EOO']


def fechas(r, q, M, H):
    mejores = {}
    pares_minimos = 0
    while (1 << (M+pares_minimos)) <= 2*potencia(M):
        pares_minimos += 1
    for j in range(H+1):
        if mejores and j+M+pares_minimos >= max(cita.h for cita in mejores.values()):
            break
        m = M+j
        modulo = potencia(m)
        y = potencia(j)*(r+q)*pow(q << j, -1, modulo)-1
        for tipo, palabra in caminos_de_frontera(m, y).items():
            e = palabra.count('E')
            assert palabra.count('O') == m
            for objetivo in (1, 2, 64):
                for cola in opciones(M, e, tipo, objetivo):
                    cita = Cita(j, palabra, cola)
                    if objetivo not in mejores or cita.h < mejores[objetivo].h:
                        mejores[objetivo] = cita
    return mejores


def levantar(r, q, M, H, cita, objetivo):
    modulo = potencia(M)
    binario = 1 << (H+3)
    periodo = binario*modulo
    x = binario*((r+q)*pow(q*binario, -1, modulo) % modulo + modulo)-1
    # Este representante inicial permite comparar también los interceptos físicos.
    suelo = (r+q+100) << (2*cita.h+2)
    x += max(0, (suelo-x+periodo-1)//periodo)*periodo
    y = x
    for _ in range(cita.j):
        y = paso(y)
    valor = y
    for letra in cita.frontera:
        if letra == 'E':
            valor *= 2
        else:
            valor, resto = divmod(2*valor-1, 3)
            assert resto == 0
    salto = binario << (M+cita.frontera.count('E'))
    for letra in cita.cola:
        if letra == 'O':
            k = (2-valor)*pow(salto, -1, 3) % 3
            x += k*periodo
            periodo *= 3
            valor, resto = divmod(2*(valor+k*salto)-1, 3)
            assert not resto
        else:
            valor *= 2
        salto *= 2
    if objetivo == 64:
        k = -valor*pow(salto, -1, 3) % 3
        x += k*periodo
        valor += k*salto
        periodo *= 3
        salto *= 3
        assert valor % 24 == 3
    assert 0 < valor < objetivo*x and (q*x-r) % modulo == 0
    assert (x+1) % binario == 0
    palabra = cita.frontera+cita.cola
    for a, b in ((valor, x), (valor+salto, x+periodo)):
        for letra in reversed(palabra):
            assert a % 2 == int(letra == 'O')
            a = paso(a)
        for _ in range(cita.j):
            b = paso(b)
        assert a == b
    g = Fraction(salto, periodo)
    assert g < objetivo and g.denominator >= 9
    if objetivo == 2:
        assert valor not in {x, (4*x-1)//3, (3*x+1)//2, 2*x}
    return x, valor, g


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--trits', nargs='+', type=int, required=True)
    ap.add_argument('--horizonte', type=int, required=True)
    ap.add_argument('--referencia', choices=['737902/6385', '784445/11513'], required=True)
    args = ap.parse_args()
    if min(args.trits) < 2 or args.horizonte < 2:
        ap.error('Se requieren al menos dos trits y dos pasos de destino.')
    r, q = map(int, args.referencia.split('/'))
    for M in args.trits:
        resultados = fechas(r, q, M, args.horizonte)
        valores = []
        for objetivo in (64, 2, 1):
            cita = resultados[objetivo]
            _, _, g = levantar(r, q, M, args.horizonte, cita, objetivo)
            valores.append(f'{cita.h} (j={cita.j}, g={g})')
        print(f'M={M}: A, visita extra hasta 2x, menor: '+', '.join(valores)+'.', flush=True)
