"""Certificados de primera cita equilibrada arbitrariamente tardía a t=12."""
import argparse
from pathlib import Path
import sys

from cotejar_rutas import menores_equilibrados
from construir_visita_cuarto import construir, etiqueta, paso
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from cotejar_tres_familias import pasa


def palabra(x, largo):
    bits = []
    for _ in range(largo):
        bits.append(x % 2)
        x = paso(x)
    return bits


def representante(bits):
    # Al aumentar el inicio en 2^j su imagen aumenta en 3^s, que es impar.
    m = x = s = 0
    for j, bit in enumerate(bits):
        if x % 2 != bit:
            m += 2**j
            x += 3**s
        s += bit
        x = paso(x)
    return m


def verificar_cita(m, j, q, d):
    # Recorre físicamente los tres sitios y comprueba cada prefijo.
    a, b, c = m-4, m, m-1
    sa = sb = sc = 0
    for i in range(d):
        assert 3**sb >= 2**i and b >= m
        assert ((a, sa) == (b, sb)) == (i >= j)
        assert (c, sc) != (b, sb)
        sa += a % 2
        sb += b % 2
        sc += c % 2
        a, b, c = paso(a), paso(b), paso(c)
    assert sb == q and 3**sb < 2**d and b < m


def clase_12(sector, k):
    if k < 9:
        raise ValueError("El certificado común a los dos sectores requiere k ≥ 9.")
    if sector == 3:
        inicio, e, x, y, z, largo = 110591, 18, -34, -91, -271, 33
        cierre, j, q = "00100100", 26+33*k, 15+21*k
        ventaja = k-3
        resto32 = 912371711
    elif sector == 7:
        inicio, e, x, y, z, largo = 487423, 19, -5, -7, -2, 3
        cierre, j, q = "10000100100", 30+3*k, 18+2*k
        ventaja = k-2
        resto32 = 3227480063
    else:
        raise ValueError("Se requiere el sector 3 o 7.")
    prefijo = palabra(inicio, e)
    bloque = palabra(y, largo)
    assert etiqueta(y, largo) == (y, sum(bloque))
    assert etiqueta(x, largo) == (x, sum(bloque))
    sy = etiqueta(inicio, e)[1]
    sz = etiqueta(inicio-1, e)[1]
    assert sz+etiqueta(z, largo*k)[1]-(sy+k*sum(bloque)) == ventaja
    bits = prefijo + bloque*k + list(map(int, cierre))
    assert len(bits) == j and sum(bits) == q
    d = (3**q).bit_length()
    m = representante(bits+[0]*(d-j))
    assert m % 2**32 == resto32
    assert m >= 2
    m += 2**d*((-m*pow(2**d, -1, 3**9)) % 3**9)
    assert pasa(m, 0, 32) and menores_equilibrados(m, 20) == []

    verificar_cita(m, j, q, d)
    return m, j, q, d


def repetir(sector, k):
    _, j, q, d = clase_12(sector, k)
    return j, q, d


def repetir_512(sector, k):
    if k < 24:
        raise ValueError("La construcción en la rampa 512 requiere k ≥ 24.")
    if sector == 3:
        bits, resto, mag, tramo = 3, 6, 160, 459
        cierre, j, q = "111000001", 1753+3*k, 1135+2*k
        modelo_trio = -2249619540105951894465928286513
    elif sector == 7:
        bits, resto, mag, tramo = 2, 1, 150, 555
        cierre, j, q = "010001", 1822+3*k, 1182+2*k
        modelo_trio = -4608953417139030720744158324581525
    else:
        raise ValueError("Se requiere el sector 3 o 7.")
    anterior, llegada, *_ = construir(512, sector, bits, resto)
    e = llegada-3
    x, s = etiqueta(anterior-4, e)
    y, v = etiqueta(anterior, e)
    z, w = etiqueta(anterior-1, e)
    assert y == x+1 and s == v and w >= v
    y_virtual = 1-mag
    assert z+3**(w-v)*(y_virtual-y) == modelo_trio
    patron = palabra(anterior, e) + palabra(y_virtual, tramo)
    yc, peso = etiqueta(y_virtual, tramo)
    xc, _ = etiqueta(-mag, tramo)
    zc, peso_trio = etiqueta(modelo_trio, tramo)
    assert etiqueta(yc, 3) == (yc, 2) and etiqueta(xc, 3) == (xc, 2)
    assert zc == -1 and w+peso_trio+k-v-peso > cierre.count("1")
    patron += palabra(yc, 3)*k + list(map(int, cierre))
    assert len(patron) == j and sum(patron) == q
    d = (3**q).bit_length()
    candidato = representante(patron+[0]*(d-j))
    verificar_cita(candidato, j, q, d)
    return j, q, d


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repeticiones", required=True, nargs="+", type=int)
    args = p.parse_args()
    if min(args.repeticiones) < 9:
        p.error("Se requiere k ≥ 9.")
    for sector in (3, 7):
        for k in args.repeticiones:
            j, q, d = repetir(sector, k)
            print(f"Sector {sector}, k={k}, primera cita={j}, impares={q}, descenso={d}, adelanto={d-j}.")
            if k >= 24:
                j, q, d = repetir_512(sector, k)
                print(f"Rampa 512, sector {sector}, k={k}, primera cita={j}, impares={q}, "
                      f"descenso={d}, adelanto={d-j}.")
