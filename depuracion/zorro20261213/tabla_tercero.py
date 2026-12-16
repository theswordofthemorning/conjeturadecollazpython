"""Generar las filas de TablaTercero.lean y las progresiones en k y l."""
import argparse
import csv
from math import gcd
from pathlib import Path

RAMAS = (
    ('cinco', 0, 5, 8, 0, 3888, 128),
    ('siete', 0, 7, 8, 2, 11664, 3296),
    ('dos', 2, 5, 32, 15, 34992, 16688),
)


def hojas(u, r, a, b, g=1, c=0, n=0):
    resto = 20-n
    if (b-c) % gcd(a, g):
        return
    if (2**resto*a >= 3**resto*g*81*u and
            2**resto*(b+g) >= 3**resto*g*81*r+2**resto*c):
        return
    for escala, origen, margen in ((9, 2, 0), (81, 20, 1)):
        if a >= g*escala*u and b+g*escala*margen > c+g*(escala*r+origen):
            continue
        divisor = gcd(a, g*escala)
        if (c+g*origen-b) % divisor:
            continue
        assert escala == 81
        modulo, paso = g*escala//divisor, a//divisor
        base = ((c+g*origen-b)//divisor*pow(paso, -1, modulo)) % modulo
        indice = (a*base+b-c-g*origen)//(g*escala)
        yield n, a, b, g, c, modulo, paso, base, indice, divisor
    if resto:
        yield from hojas(u, r, 2*a, 2*b, g, 2*c, n+1)
        yield from hojas(u, r, 2*a, 2*b, 3*g, 2*c+g, n+1)


def generar(lean, tabla):
    contenido = ['/- Generado por tabla_tercero.py. El núcleo comprueba cada certificado. -/',
                 'import FilaTercero', 'namespace TablaTercero', 'open ArbolSalida FilaTercero',
                 '', 'set_option maxRecDepth 4096', 'set_option maxHeartbeats 5000000', '']
    filas = []
    for nombre, s, f, u, r, a, b in RAMAS:
        lineas = []
        for n, x, y, g, c, m, p, t, l, divisor in hojas(u, r, a, b):
            lineas.append(f'  ⟨{n},⟨{x},{y},{g},{c}⟩,{m},{p},{t},{l},{divisor}⟩')
            filas.append((s, f, n+4, u*t+r, u*m, l, p))
        contenido.extend([f'def {nombre} : List Fila := [', ',\n'.join(lineas)+']', '',
                          f'theorem cert_{nombre} : Certificado {u} {r} ⟨{a},{b},1,0⟩ {nombre} :=',
                          '  by decide +kernel', '', f'#print axioms cert_{nombre}', ''])
    contenido.extend(['theorem cantidades : cinco.length=41 ∧ siete.length=38 ∧ dos.length=13 :=',
                      '  by decide +kernel', '', '#print axioms cantidades', 'end TablaTercero'])
    lean.write_text('\n'.join(contenido)+'\n', encoding='utf-8')
    with tabla.open('w', newline='', encoding='utf-8') as archivo:
        escritor = csv.writer(archivo, lineterminator='\n')
        escritor.writerow(('s', 'f', 'j', 'base_k', 'paso_k', 'base_l', 'paso_l'))
        escritor.writerows(sorted(filas))
    assert len(set(filas)) == len(filas) == 92


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    parser.add_argument('tabla', type=Path)
    args = parser.parse_args()
    generar(args.lean, args.tabla)
