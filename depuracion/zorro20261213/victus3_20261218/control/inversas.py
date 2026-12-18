"""Conteo por sufijos. Evita la caída y toda preimagen mejor de hasta D impares.

La unidad del resultado es la fracción de parámetros del padre 212383.
Los pasos H se miden desde P, con T prolongado después de 1.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
from decimal import Decimal, localcontext
from functools import lru_cache
import csv


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 18
        return Decimal(x.numerator) / Decimal(x.denominator)


def mejor(c, d):
    # Llamamos precio a 3^impares / 2^pasos, mayor es mejor.
    # La inversa exclusivamente par nunca mejora el precio 1.
    @lru_cache(None)
    def buscar(z, queda):
        r = (Fraction(1),0,0)
        if queda:
            for i in range(1 if z % 3 == 2 else 2, (3**queda).bit_length(), 2):
                num = (z << i)-1
                if num % 3:
                    continue
                anterior = num//3
                precio, k, e = buscar(anterior % (3**(queda-1)), queda-1)
                r = max(r, (3*precio/(1 << i), k+i, e+1))
        return r
    return buscar(c,d)


def limites(h):
    w = 0
    um = []
    for j in range(h+1):
        if 3**w < 2**j:
            w += 1
        um.append(w)
    return um


def construye(h, d):
    assert 0 <= d <= 10 and h >= 16
    m = 3**d
    residuos = [c for c in range(m) if d == 0 or c%3]
    destinos = {c: ((c*((m+1)//2)) % m, ((3*c+1)*((m+1)//2)) % m)
                for c in residuos}
    precios = {c: mejor(c,d) for c in residuos}
    um = limites(h)
    topes = {}
    for _, i, e in set(precios.values()):
        assert i < 16
        topes[i,e] = [0]*16 + [um[j-i]+e for j in range(16,h+1)]
    barrera = {c: topes[i,e] for c,(_,i,e) in precios.items()}
    return m,residuos,destinos,precios,barrera


def inicial(perfil,m,barrera):
    # Tras 30 se conserva una palabra por cada t mod 2^14.
    # La condición de un lado se decide con los bits siguientes.
    casillas = Counter()
    for a, letra in enumerate(perfil):
        if letra in ".=":
            continue
        y = 574085+1594323*a
        w = 11
        for j in range(16,31):
            if w < barrera[y%m][j]:
                break
            if j == 30:
                b = -1 if letra == "-" else int(letra == "<")
                casillas[w,y%m,y%3,b] += 1
            else:
                w += y%2
                y = (3*y+1)//2 if y%2 else y//2
    return casillas


def decidir(h, inicio, destinos, barrera):
    # Las palabras con b pendiente se ramifican hasta la próxima
    # aparición de un sitio 1 mod 3, seguida del bit prescrito.
    # En d=0 aún hay que seguir el resto módulo tres para el piloto.
    via = {}
    abiertas = Counter()
    via[30] = Counter()
    for (w,c,r,b), n in inicio.items():
        if b < 0:
            via[30][w,c] += n
        else:
            abiertas[w,c,r,b] += n
    for j in range(31,h+1):
        sigue = Counter()
        via[j] = Counter()
        for (w,c,r,b), n in abiertas.items():
            for e in range(2):
                u = destinos[c][e]
                if w+e < barrera[u][j]:
                    continue
                if r == 1:
                    if e == b:
                        via[j][w+e,u] += n
                else:
                    sigue[w+e,u,1+e,b] += n
        abiertas = sigue
    return via, sum(abiertas.values())


def cuenta(h,d,perfil,vector=None):
    assert 30 <= h and len(perfil) == 16384
    m, residuos, destinos, precios, barrera = construye(h,d)
    inicio = inicial(perfil, m, barrera)
    via, doble = decidir(h,inicio,destinos,barrera)
    f = {c:[0]*barrera[c][h] + [1]*(h+1-barrera[c][h]) for c in residuos}
    for j in range(h,15,-1):
        if j >= 30:
            doble += 2*sum(n*f[c][w] for (w,c),n in via[j].items())
        if j == 16:
            break
        g = {}
        for c in residuos:
            k = barrera[c][j-1]
            par, impar = destinos[c]
            g[c] = [0]*k + [a+b for a,b in zip(f[par][k:j], f[impar][k+1:j+1])]
        f = g
    universo = 2**(h-16)
    if vector is not None:
        for c in residuos:
            for w in range(11,17):
                vector[w,c] = f[c][w]
    directa = Fraction(f[574085%m][11], universo)
    total = Fraction(doble*3791597, 2*3**14*universo)
    assert 0 < total <= directa <= 1
    return directa,total


def ejecutar(piloto, salida, pruebas, referencia):
    perfil = (piloto/"datos/perfil_30.txt").read_text().strip()
    base = {}
    with (piloto/"datos/cruce.csv").open() as f:
        for h, n, a in list(csv.reader(f))[1:]:
            base[int(h)] = Fraction(int(n),int(a))
    v,p,ipp,a = (Fraction(*map(int,l.split())) for l in referencia.read_text().splitlines())
    base[8192] = p
    previo = {}
    with salida.open("w",newline="") as f:
        escritor = csv.writer(f,lineterminator="\n")
        escritor.writerow(["H","D","sin_piloto_num","sin_piloto_den","con_piloto_num","con_piloto_den"])
        for par in pruebas:
            h, d = map(int,par.split("/"))
            bruto, neto = cuenta(h,d,perfil)
            if d == 0 and h in base:
                assert neto == base[h]
            if d == 0 and h == 8192:
                assert bruto == v
            if d >= 1 and h == 8192:
                assert neto <= a
            if (h,d-1) in previo:
                b,c = previo[h,d-1]
                assert bruto <= b and neto <= c
            previo[h,d] = bruto,neto
            escritor.writerow([h,d,bruto.numerator,bruto.denominator,neto.numerator,neto.denominator])
            f.flush()
            print(h,d,decimal(bruto),decimal(neto),flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesita assert")
    p = ArgumentParser(description=__doc__)
    for opcion in ("piloto","salida","referencia"):
        p.add_argument("--"+opcion,type=Path,required=True)
    p.add_argument("--pruebas",nargs="+",required=True)
    ejecutar(**vars(p.parse_args()))
