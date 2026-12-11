"""Control exacto del transporte creciente de piezas de carga entre ventanas."""

from argparse import ArgumentParser
from collections import Counter
import csv
from fractions import Fraction
from pathlib import Path

from verificar_ventanas import contadores_directos
from verificar_frontera import imponer_clases
from verificar_rachas import primeras_llegadas, prefijo


D = Fraction(1 << 24, 9)


def levantar(t):
    n, e, o = imponer_clases(t, 0, 20, 0, 0, 1, 1)
    assert (e, o) == (24, 2) and n % 3 == 1
    assert Fraction(0) < t-n/D < Fraction(1, 32)
    return n


def imagen(x, m, h):
    assert x > 1 and x % 2 and m >= 1 and h >= 0
    t = (3*x+1)//2
    r = t
    for _ in range(m):
        r = levantar(r)
    assert 0 < t-r/D**m < Fraction(1, 16)
    return r << h


def comprobar_familias():
    anterior = 0
    for t in range(2, 300):
        if t % 3:
            v = levantar(t)
            assert v > anterior and prefijo(v, 24) == (t, 2)
            anterior = v
    for m, h in [(1, 0), (2, 3), (4, 1)]:
        anteriores = []
        escala = Fraction(3, 2)*(1 << h)*D**m
        delta = 1+20*m+h
        assert escala == (1 << delta)*Fraction(4, 3)**(2*m-1)
        for x in range(3, 803, 2):
            n = imagen(x, m, h)
            assert Fraction(0) < n/escala-x < 1
            assert prefijo(n, 24*m+h) == ((3*x+1)//2, 2*m)
            anteriores.append(n)
        assert all(x < y for x,y in zip(anteriores, anteriores[1:]))
    # Los restos del prefijo final cambian con la entrada; sus imagenes siguen ordenadas.
    for u, v, r2, r3 in [(1, 1, 1, 2), (2, 2, 3, 1), (3, 1, 4, 0)]:
        _, op = prefijo(r2, u)
        periodo = 2*3**(v+op+1)
        s = periodo+12
        delta = u+s-2*(op+2)
        anterior = 0
        for t in range(15, 85):
            if t % 3:
                n, e, o = imponer_clases(t, 0, delta, u, r2, v, r3)
                assert n > anterior and (e, o) == (u+s, op+2)
                assert prefijo(n, e) == (t, o)
                anterior = n


def piezas_impares(firmas, inicio, fin):
    conteos, piezas = Counter(), Counter()
    previo = None
    for x in range(inicio | 1, fin, 2):
        e, o = firmas[x]
        q = e-2*o
        conteos[q] += 1
        if q != previo:
            piezas[q] += 1
        previo = q
    return conteos, piezas


def comprobar_impares(bits):
    fin = 1 << bits
    firmas = primeras_llegadas(fin)
    for x in range(3, fin//4, 2):
        e, o = firmas[x]
        assert firmas[4*x+1] == (e+2, o)
    for b in range(6, bits):
        for inicio in ((1 << b), (1 << b)+5):
            for final in (inicio+31, (1065*inicio+999)//1000):
                if final > fin:
                    continue
                totales, piezas = piezas_impares(firmas, inicio, final)
                for j in range(1, (b-2)//2+1):
                    paso = 4**j
                    fuente, _ = piezas_impares(firmas, (inicio+paso-1)//paso,
                                               (final+paso-1)//paso)
                    for q in set(totales) | {p+2*j for p in fuente}:
                        error = abs(totales[q]-paso*fuente[q-2*j])
                        assert error <= (paso-1)*piezas[q]+2*paso


def comprobar_ventana_ancha():
    anterior = 0
    for t in range(2, 220):
        if t % 3 == 0:
            continue
        v, e, o = imponer_clases(t, 0, 60, 0, 0, 2, 1)
        assert (e, o) == (64, 2) and v % 9 == 1 and v > anterior
        assert prefijo(v, 64) == (t, 2)
        assert 0 < t-Fraction(9*v, 1 << 64) < Fraction(1,512)
        w = (4*v-1)//3
        assert w % 3 == 1 and prefijo(w, 2) == (v, 1)
        anterior = v
    for d in (3000, 20000):
        for r in range((d+999)//1000, d//500+1):
            # Se escoge la potencia de 4/3 más cercana a 2^r en escala logarítmica.
            k = 1
            while Fraction(4,3)**(2*k+1) < (1 << (2*r)):
                k += 1
            m = (k+1)//2
            opcion = k-(2*m-1)
            h = d-r-1-60*m
            escala = Fraction(3,2)*(1 << h)*Fraction(1 << 64,9)**m*Fraction(4,3)**opcion
            assert opcion in (0,1) and h >= 0
            assert Fraction(3,4) <= (escala/(1 << d))**2 <= Fraction(4,3)


def comprobar_seleccion():
    # Alineación exacta en un margen de escala del 1 %, sin evaluar logaritmos.
    d = 4800
    for extra in (Fraction(1), Fraction(128, 27)):
        origenes = set()
        for m in range(1, d//48+1):
            fase = Fraction(4, 3)**(2*m-1)*extra
            k = fase.numerator.bit_length()-fase.denominator.bit_length()
            for entero in (k-1, k, k+1):
                razon = fase / (Fraction(2)**entero)
                if Fraction(100, 101) < razon < Fraction(101, 100):
                    delta = d-entero
                    h = delta-1-20*m
                    assert h >= 0
                    escala = Fraction(3, 2)*(1 << h)*D**m*extra
                    assert escala/(1 << d) == razon
                    origenes.add(-delta)
        assert len(origenes) >= 2


def comprobar_separadores():
    semilla = range(101, 1500, 2)
    firmas = primeras_llegadas(max(semilla))
    marcas = []
    for x in semilla:
        e, o = firmas[x]
        n = imagen(x, 2, 3)
        # Se quita el paso desde el impar x a su sucesor común.
        e_destino, o_destino = e-1+48+3, o-1+4
        assert prefijo(n, e_destino) == (1, o_destino)
        assert prefijo(n, e_destino-1)[0] == 2
        # La verificación siguiente sí comprueba el primer 1.
        z = n
        for _ in range(e_destino):
            assert z > 1
            z = (3*z+1)//2 if z % 2 else z//2
        assert z == 1 and e_destino-2*o_destino == e-2*o+44
        marcas.append((n, e-2*o))
    assert all(a[0] < b[0] for a, b in zip(marcas, marcas[1:]))
    for q in (-12, 0, 6):
        posiciones = [a[0] for i,a in enumerate(marcas)
                      if a[1] == q and (i == 0 or marcas[i-1][1] != q)]
        assert len(posiciones) >= 2
        print(f"Carga fuente {q}, destino {q+44}: {len(posiciones)} piezas distintas "
              "certificadas por sus separadores.")


def certificado_399():
    inicio = 1 << 18
    fin = (1065*inicio+999)//1000
    firmas = primeras_llegadas(fin)
    filas = []
    ultima = None
    ocupacion = 0
    for x in range(inicio+1, fin, 2):
        e, o = firmas[x]
        q = e-2*o
        if q == -12:
            ocupacion += 1
            if ultima != q:
                n = imagen(x, 2, 3)
                ep, op = contadores_directos(n)
                assert ep-2*op == 32
                separador = es = os = ""
                if filas:
                    separador = imagen(x-2, 2, 3)
                    es, os = contadores_directos(separador)
                    assert filas[-1][1] < separador < n and es-2*os != 32
                filas.append((x, n, ep, op, separador, es, os))
        ultima = q
    assert (ocupacion, len(filas)) == (590, 399)
    inferior = imagen(inicio+1, 2, 3)
    ultimo_impar = fin-2 if fin % 2 else fin-1
    superior = imagen(ultimo_impar, 2, 3)
    assert (inferior, superior) == (10931459492128402088, 11641944023162038952)
    assert inferior <= filas[0][1] <= filas[-1][1] <= superior
    assert 1000*superior < 1065*inferior
    print(f"399 piezas de carga +32 certificadas en [{inferior}, {superior}].")
    return filas


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=range(9, 20), default=16)
    parser.add_argument("--certificado", type=Path,
                        help="Escribe los 399 testigos y los 398 separadores en CSV.")
    args = parser.parse_args()
    comprobar_impares(args.bits)
    comprobar_familias()
    comprobar_ventana_ancha()
    comprobar_seleccion()
    comprobar_separadores()
    filas = certificado_399()
    if args.certificado:
        with args.certificado.open("w", newline="", encoding="utf-8") as archivo:
            tabla = csv.writer(archivo, lineterminator="\n")
            tabla.writerow(("fuente_impar", "testigo", "E", "O", "separador_previo", "E_sep", "O_sep"))
            tabla.writerows(filas)
