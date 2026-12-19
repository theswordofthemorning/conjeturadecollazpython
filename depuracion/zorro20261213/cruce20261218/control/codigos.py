"""Contraste de la clasificación de Victus 3 por códigos laterales.

La tabla de precios se forma con prefijos físicos hacia delante. Las palabras
del prototipo sólo proponen distinciones. Se prueban y se verifica después el
cierre de cada clase propuesta bajo las dos letras hasta eliminar toda duda.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path


def centro(r):
    w = 0
    for _ in range(16):
        w += r % 2
        r = r // 2 if r % 2 == 0 else (3*r+1) // 2
    return w, r


def leer(archivo):
    with archivo.open() as entrada:
        registros = csv.reader(entrada)
        next(registros)
        yield from registros


class Precios:
    def __init__(self, limite):
        maximo = (3**limite).bit_length()
        razones = {(e, k): Fraction(3**e, 2**k)
                   for e in range(limite+1) for k in range(maximo) if 3**e >= 2**k}
        self.lista = sorted(razones.values())
        assert self.lista[0] == 1 and len(self.lista) < 256
        indice = {v: i for i, v in enumerate(self.lista)}
        self.tercio = [indice[max(Fraction(1), v/3)] for v in self.lista]
        self.tabla = [bytearray(3**e) for e in range(limite+1)]
        datos = {p: (3**p[0], pow(2, -p[1], 3**p[0]), indice[v])
                 for p, v in razones.items()}

        def extender(e, k, b):
            # 2^k T^k(x) = 3^e x + b. Si una parte inicial tiene
            # ganancia <= 1, suprimirla conserva el destino y no empeora.
            if (e, k) not in datos:
                return
            m, inverso, rango = datos[e, k]
            c = b * inverso % m
            if rango > self.tabla[e][c]:
                self.tabla[e][c] = rango
            extender(e, k + 1, b)
            extender(e + 1, k + 1, 3*b + 2**k)

        extender(0, 0, 0)
        for e in range(1, limite+1):
            abajo = self.tabla[e-1]
            fila = self.tabla[e]
            for i, r in enumerate(fila):
                fila[i] = max(r, abajo[i % len(abajo)])

    @lru_cache(None)
    def umbral(self, j, u):
        i = len(self.lista)-1
        while i and self.lista[i].numerator * 2**j > self.lista[i].denominator * 3**u:
            i -= 1
        return i if 3**u >= 2**j else -1


class Prueba:
    def __init__(self, precios, d):
        self.precio = precios
        self.m = m = 3**d
        self.cargo = bytearray(2*m)
        self.par = array("I", [0]) * (2*m)
        self.impar = array("I", [0]) * (2*m)
        iz, medio, de = precios.tabla[d-1:d+2]
        mitad = (m+1)//2
        for x in range(m):
            r = x%3
            if not r:
                continue
            y = (x * mitad % m)*2
            z = ((3*x+1)*mitad % m)*2
            self.cargo[2*x] = max(iz[x//3], precios.tercio[medio[x]])
            self.cargo[2*x+1] = max(medio[x], precios.tercio[de[3*x+r]])
            if r == 1:
                self.par[2*x], self.impar[2*x] = y, y+1
                self.par[2*x+1], self.impar[2*x+1] = z, z+1
            else:
                self.par[2*x], self.par[2*x+1] = y, y+1
                self.impar[2*x], self.impar[2*x+1] = z, z+1

    def acepta(self, w, c, palabra):
        s = int(palabra[0])
        assert s in (0, 1) and c % 3
        v = 2*c + s
        u = w + s - 1
        for k, letra in enumerate(palabra):
            if k:
                assert letra in "01"
                v = self.par[v] if letra == "0" else self.impar[v]
                u += int(letra)
            if self.cargo[v] > self.precio.umbral(16+k, u):
                return False
        return True

    def iguales(self, w, grupo):
        # Se exploran conjuntos de estados alcanzados por todos los prefijos
        # viables de la clase. Si todos caen juntos, el resto da igual.
        par, impar, cargo = self.par, self.impar, self.cargo
        umbral = self.precio.umbral
        total = colas = tope = 0

        @lru_cache(75000)
        def comprobar(j, u, estados):
            nonlocal total, colas, tope
            if len(estados) == 1:
                return
            total += 1
            tope = max(j, tope)
            q = umbral(j, u)
            if q < 0:
                return
            vivo = cargo[next(iter(estados))] <= q
            assert all((cargo[x] <= q) == vivo for x in estados), (j, u, estados)
            if not vivo:
                return
            hijos0 = frozenset(par[x] for x in estados)
            hijos1 = frozenset(impar[x] for x in estados)
            if hijos1 <= estados:
                # Un 1 aumenta 3^u/2^j. Tras cualquier cantidad de unos,
                # se acepta también el cero y ambas letras siguientes
                # conducen a estados únicos. No se presupone el resto -1.
                piso = umbral(j+1, u)
                if (all(cargo[x] <= piso for x in hijos0)
                        and len({par[x] for x in hijos0}) == 1
                        and len({impar[x] for x in hijos0}) == 1):
                    colas += 1
                    return
            comprobar(j+1, u, hijos0)
            comprobar(j+1, u+1, hijos1)

        for s in (0, 1):
            comprobar(16, w+s-1, frozenset(2*c+s for c in grupo))
        comprobar.cache_clear()
        return total, colas, tope

def auditar(padres, pip, separa, detalle, destino, maximo):
    lista = [int(r.split()[0]) for r in padres.read_text().splitlines()]
    assert len(lista) == len(set(lista)) == 6800
    datos = {r: centro(r) for r in lista}
    assert Counter(w for w, x in datos.values()) == {11: 2625, 12: 2465, 13: 1250,
                                                   14: 385, 15: 70, 16: 5}
    tipos = {r: tipo for r, tipo, *_ in map(json.loads, pip.read_text().splitlines())}
    assert set(tipos) == {r for r, (w, x) in datos.items() if w == 11}
    assert Counter(tipos.values()) == {"F": 1055, "C": 26, "I": 1544}
    for r, t in tipos.items():
        assert (datos[r][1]%3 == 1) == (t == "F")
    palabras = defaultdict(list)
    for d, w, codigo in leer(separa):
        palabras[int(d), int(w)].append(codigo)
    prototipo = {}
    for d, w, c, r, numero in leer(detalle):
        assert (int(d), int(w), int(c)) not in prototipo
        prototipo[int(d), int(w), int(c)] = int(r), int(numero)
    precios = Precios(maximo+1)
    with (destino/"grupos.csv").open("w") as f, (destino/"codigo10101.csv").open("w") as g:
        print("D,w11,w12,w13,w14,w15,w16,total,piloto,estados,colas,reloj_max", file=f)
        print("D,tipo,padres,aceptan,grupo_piloto,acepta_piloto", file=g)
        for d in range(1, maximo+1):
            modelo = Prueba(precios, d)
            grupos = defaultdict(lambda: defaultdict(list))
            for r, (w, x) in datos.items():
                grupos[w][x % modelo.m].append(r)
            assert sum(map(len, grupos.values())) == sum(t[0] == d for t in prototipo)
            cantidades = []
            piloto = []
            estados = colas = tope = 0
            for w in sorted(grupos):
                clases = defaultdict(list)
                for c in grupos[w]:
                    firma = tuple(modelo.acepta(w, c, palabra) for palabra in palabras[d,w])
                    clases[firma].append(c)
                cantidades.append(len(clases))
                for clase in clases.values():
                    miembros = [r for c in clase for r in grupos[w][c]]
                    for c in clase:
                        assert prototipo[d,w,c] == (min(miembros), len(miembros)), (d,w,c)
                    t, a, b = modelo.iguales(w, clase)
                    estados += t
                    colas += a
                    tope = max(tope, b)
                    if 212383 in miembros:
                        piloto = miembros
            assert piloto
            for tipo in "FCI":
                miembros = [r for r in tipos if tipos[r] == tipo]

                def pasa(r):
                    return modelo.acepta(11, datos[r][1] % modelo.m, "10101")

                print(d, tipo, len(miembros), sum(map(pasa, miembros)), len(set(piloto) & set(miembros)),
                      int(pasa(212383)), sep=",", file=g)
            print(d, *cantidades, sum(cantidades), len(piloto), estados, colas, tope,
                  sep=",", file=f, flush=True)
            if d in (8, 9, 10, 11, 12, 13):
                with (destino/f"piloto{d}.csv").open("w") as h:
                    print("r,X,resto,tipo", file=h)
                    for r in sorted(piloto):
                        x = datos[r][1]
                        print(r, x, x % modelo.m, tipos[r], file=h, sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for a in ("padres", "pip", "separa", "detalle", "destino"):
        p.add_argument("--"+a, type=Path, required=True)
    p.add_argument("--maximo", type=int, required=True, choices=range(1, 14))
    auditar(**vars(p.parse_args()))
