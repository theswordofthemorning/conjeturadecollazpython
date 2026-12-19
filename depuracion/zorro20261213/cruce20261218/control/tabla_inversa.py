"""Cotejo exterior de la aritmética de las filas de LiftReplay.Optimized.

El contenido de cada fila es el de la revisión indicada en banthia/fuentes.sha256.
Lean prueba las leyes de transporte, la validez de los perfiles y la malla.
Aquí se comprueba cada uso de esas premisas y el desplazamiento del reloj.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
import re


def campo(x, i, largo):
    return x >> i & (2**largo - 1)


def datos(carpeta, archivo):
    texto = (carpeta/(archivo+".lean")).read_text()
    return {k: int(n, 16) for k, n in re.findall(r"def (\w+) : ℕ :=\s+0x([0-9a-fA-F]+)", texto)}


def perfil(p):
    salto = p % 2
    ancho = campo(p, 1, 13)
    corto = 3 + campo(p, 14, 1)
    desfase = campo(p, 15, 13)
    mult = [corto] + [campo(p, 14+14*j, 7) for j in range(1, 5)]
    esperas = [0] + [campo(p, 21+14*j, 7) for j in range(1, 5)]
    return salto, ancho, desfase, mult, esperas


@cache
def confirma(u, x, y, arriba):
    d = 2**24
    assert 0 <= u <= d
    for v, n in [(u, x), (d-u, y)]:
        if arriba:
            assert v**65536 << n >= 1 << (24*65536)
        else:
            assert v**65536 << n <= 1 << (24*65536)


def reproducir(lift, inicio, salida):
    assert 846 <= inicio <= 1122
    assert (1040**65536 << 90) <= 1041**65536
    tablas = datos(lift, "LiftOptimizedLedger")
    malla = datos(lift, "LiftRecords")
    ps = datos(lift, "LiftOptimized")["packedProfiles"]
    alzar = datos(lift, "LiftData")["liftValues"]
    perfiles = [perfil(campo(ps, j*72, 72)) for j in range(1160)]
    inferior = [campo(malla["packedLower"], j*28, 28) for j in range(15325)]
    superior = [campo(malla["packedUpper"], j*28, 28) for j in range(15325)]
    reflejos = tablas["packedReflect"]
    filas = {}
    cuenta = Counter()
    usadas = set()
    with salida.open("w") as f:
        print("cifras,k,impares,celdas,precio_mayor,deficit_maximo,coste_maximo_original", file=f, sep=",")
        for k in range(6, 183):
            for q, sufijo in [(600, "c"), (2400, "f")]:
                etiqueta = sufijo+str(k).zfill(3)
                fila = tablas.get("claims"+etiqueta, 0)
                respaldo = tablas.get("moves"+etiqueta, 0)
                if not fila:
                    assert not respaldo
                    continue
                cantidad = fila % 4096
                assert cantidad and fila >> (12+40*cantidad) == 0
                assert respaldo >> (80*cantidad) == 0
                filas[q, k] = []
                for j in range(cantidad):
                    dato = campo(fila, 12+40*j, 40)
                    ruta = campo(respaldo, 80*j, 80)
                    modo = ruta % 8
                    cuenta[modo] += 1
                    celda = dato % 4096
                    exigido = dato >> 12
                    coste = inicio + (k-6)*187 + 107*celda
                    assert coste == 187*k + 107*celda - (1122-inicio)
                    refs = [campo(ruta, 30+12*i, 12) for i in range(4)]
                    refs.append(refs[0])

                    def anterior(escala, fila, r):
                        lista = filas.get((escala, fila), [])
                        if r >= len(lista):
                            return 0, 0
                        return lista[r]

                    if modo in (0, 1):
                        indice = campo(ruta, 3, 12)
                        usadas.add(indice)
                        salto, ancho, desfase, mult, esperas = perfiles[indice]
                        masa = sum(mult)
                        previo = k - (1+salto)
                        b = celda - salto
                        assert masa >= 2 and b >= 0
                        assert 317*(q+36+13*previo) + 6000 <= 200*ancho
                        valores = []
                        for r, demora in zip(refs, esperas):
                            pos, cota = anterior(q, previo, r)
                            assert pos + demora <= b
                            gasto = inicio + (previo-6)*187 + 107*(b-demora)
                            assert gasto + 107*demora + 187 + 294*salto == coste
                            valores.append(cota)
                        i = campo(ruta, 15, 15)

                        def ventaja(t):
                            return max(0, inferior[t]-superior[max(0, t-desfase)]-2)

                        if modo == 0:
                            assert inferior[i] <= exigido
                            total = sum(v*m for v, m in zip(valores, mult))
                            assert masa*exigido <= total + ventaja(i)
                        else:
                            a = campo(reflejos, 96*i, 96)
                            i, alto, bajo = [campo(a, 13*x, 13) for x in range(3)]
                            val = superior[max(0, 6144-i)]
                            assert sum(mult[2:]) == 0 and superior[i] <= valores[1]
                            confirma(campo(a, 39, 25), superior[i], val, True)
                            assert superior[alto]+1 < val <= 20*65536
                            assert val*masa <= inferior[bajo]*masa + ventaja(alto)
                            final = inferior[max(0, 6144-bajo)]
                            confirma(campo(a, 64, 25), inferior[bajo], final, False)
                            assert exigido <= final
                    elif modo in (2, 3):
                        pasos = modo-1
                        pos, cota = anterior(q, k-pasos, refs[0])
                        assert pos <= celda and exigido <= cota
                        assert 6*13*pasos <= 187*pasos
                    elif modo == 4:
                        pos, cota = anterior(600, k, refs[0])
                        assert q == 2400 and pos <= celda
                        assert exigido <= 256*campo(alzar, min(5376, cota//256)*12, 12)
                    else:
                        assert q == 600 and exigido <= 90
                        assert inicio + 6*13*(k-6) <= coste
                    filas[q, k].append((celda, exigido))
                mayor = max(c for c, _ in filas[q, k])
                precio = 187*k+107*mayor
                print(q, k, 36+13*k, cantidad, precio-1122+inicio,
                      max(v for _, v in filas[q, k]), precio, sep=",", file=f)
    assert filas[2400, 182] == [(2610, 26083328)]
    print("Filas", len(filas), "celdas", sum(cuenta.values()), "perfiles", len(usadas))
    print("Modos", sorted(cuenta.items()), "reflejos distintos", confirma.cache_info().misses)
    print("Reloj terminal", inicio+176*187+2610*107)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--lift", type=Path, required=True)
    p.add_argument("--inicio", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    reproducir(a.lift, a.inicio, a.salida)
