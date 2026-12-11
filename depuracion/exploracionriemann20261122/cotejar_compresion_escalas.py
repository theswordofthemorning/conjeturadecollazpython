"""Cotas de compresión y máximo exacto del reloj diádico sobre todas las traslaciones."""
import argparse
from collections import Counter
from math import comb

from cotejar_ventanas_una_orbita import paso


def etiquetas(k):
    """Etiqueta en k pasos para 0 <= x < 2^k, por extensión del bit superior."""
    tabla = [(0, 0)]
    for _ in range(k):
        nueva = []
        for desplazado in (False, True):
            for valor, impares in tabla:
                x = valor + (3**impares if desplazado else 0)
                nueva.append((paso(x), impares + x % 2))
        tabla = nueva
    return tabla


def comprimir(k, directo=False):
    origenes = etiquetas(k)
    n = len(origenes)
    extremos = {}
    for x, etiqueta in enumerate(origenes):
        valor, impares = x, 0
        for _ in range(k):
            impares += valor % 2
            valor = paso(valor)
        assert etiqueta == (valor, impares) and valor < 3**impares
        if etiqueta not in extremos:
            extremos[etiqueta] = [x, x]
        extremos[etiqueta][1] = x
    eventos = [0] * (n + 1)
    for primero, ultimo in extremos.values():
        eventos[primero + 1] += 1
        eventos[ultimo + 1] -= 1
    cuenta = len(extremos)
    maximo = cuenta
    primera_posicion = 0
    # Independiente del modo de contar fibras: sustituir directamente cada extremo saliente.
    frecuencias = Counter(origenes)
    for r in range(n):
        cuenta += eventos[r]
        assert cuenta == len(frecuencias)
        if cuenta > maximo:
            maximo, primera_posicion = cuenta, r
        if directo:
            u = 19
            finales = set()
            for x in range(u*n + r, (u+1)*n + r):
                s = 0
                for _ in range(k):
                    s += x % 2
                    x = paso(x)
                finales.add((x, s))
            assert len(finales) == cuenta
        y, s = origenes[r]
        frecuencias[y, s] -= 1
        if not frecuencias[y, s]:
            del frecuencias[y, s]
        frecuencias[y + 3**s, s] += 1
    assert cuenta + eventos[n] == len(extremos) == len(frecuencias)
    return len(extremos), maximo, primera_posicion


def recurrente(B, limite):
    cotas, tiempos = [], []
    for k in range(limite + 1):
        if k < 4:
            cotas.append(2**k)
            tiempos.append(0)
            continue
        menor = k - k // B - 3
        tiempos.append(k + tiempos[menor])
        total = 0
        for s in range(k + 1):
            j = (2*3**s - 1).bit_length()
            numero = comb(k, s)
            if j <= menor:
                numero = min(numero, cotas[j])
            total += numero
        cotas.append(total)
        assert tiempos[k] <= B*k
        assert cotas[k]**(100 if B == 24 else 20) <= (
            6**(100 if B == 24 else 20) * 2**(k*(97 if B == 24 else 19)))
    return tiempos, cotas


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximo-exacto", type=int, default=16)
    parser.add_argument("--escala", type=int, default=100)
    parser.add_argument("--candidato", type=int)
    args = parser.parse_args()
    assert args.maximo_exacto >= 0 and args.escala >= 4
    for k in sorted({x for x in (0, 1, 2, 3, 4, 6, 8, 12, 16, args.maximo_exacto)
                     if x <= args.maximo_exacto}):
        base, maximo, posicion = comprimir(k, directo=k<=6)
        print(f"k={k}, ancho={2**k}, base={base}, máximo={maximo}, primer resto={posicion}")
    if args.candidato is not None:
        if args.candidato < 1:
            parser.error("El candidato debe ser positivo.")
        k = args.maximo_exacto
        tabla = etiquetas(k)
        q, r = divmod(args.candidato, len(tabla))
        y, s = tabla[r]
        alumno = q*len(tabla) + tabla.index((y, s))
        print(f"Candidato={args.candidato}, k={k}, mínimo de su etiqueta={alumno}, "
              f"destino={y+q*3**s}, peso={s}.")
    for B in (24, 40000):
        tiempos, cotas = recurrente(B, args.escala)
        for k in sorted({x for x in (20, 32, 60, 100, args.escala) if x<=args.escala}):
            print(f"B={B}, k={k}, reloj={tiempos[k]}, cota recurrente={cotas[k]}")
    assert 2 * 966**20 > 1000**20 and 16 * 101**20 > 19 * 100**20
    assert 3**25236 < 2**39999 and 19**10000 < 2**9500 * 12**6309 * 7**3691
    assert 3**(151*24) < 2**(23*250) and 5**500 < 2**683 * 3**302


if __name__ == "__main__":
    main()
