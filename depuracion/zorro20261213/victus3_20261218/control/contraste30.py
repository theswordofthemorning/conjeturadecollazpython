"""Verificación independiente por ecuación del origen y tramos de inversiones.

Trabaja en bits. La posición b de una máscara corresponde al resto t=b mod 3^q.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
import csv

N0, PASO = 212383, 589824


def sitio(a, fecha):
    w, y = 0, N0+PASO*a
    for i in range(fecha):
        w += y%2
        y = (3*y+1)//2 if y%2 else y//2
    return w, y


@lru_cache(None)
def extensiones(qmax):
    # Se parte de U=(2^l n+c)/9. Las letras se leen desde U hacia su origen m.
    tabla = defaultdict(list)
    maximo = (3**(2+qmax)).bit_length()-1
    for l in range(4,maximo-qmax+1):
        pila = [(0,0,0)]
        while pila:
            k, q, e = pila.pop()
            if 2**(l+k)<3**(2+q):
                # 3^q m=2^k U-e. El coeficiente de t en U es 2^(16+l).
                tabla[q,l].append(e*pow(2,-k-16-l,3**q)%3**q)
                continue
            # Un impar adicional impone exactamente una nueva cifra. Agrupar los pares previos.
            if q<qmax:
                for d in range(1,maximo-l-k-(qmax-q)+2):
                    pila.append((k+d,q+1,(e<<d)+3**q))
    return tabla


@lru_cache(None)
def razon(qmax):
    return max(Fraction(2**((3**(q+2)).bit_length()-1),3**(q+2)) for q in range(1,qmax+1))


def nucleos(a, fecha, y, e, qmax, origen=N0):
    # Agotar e factores de tres, deteniéndose antes si el propio núcleo ya basta.
    n = origen+PASO*a
    assert razon(qmax) * 9 * 2**fecha * y < n*3**e
    limite = fecha+(3**(2+qmax)).bit_length()-1-qmax
    nucleo = []
    pila = [(y,0,e)]
    while pila:
        x, k, f = pila.pop()
        if 2**k * 3**f <= 9*2**fecha and x<n:
            return None
        if f==0:
            l = k-fecha
            assert l>=4
            # Forma de x al escribir t=a+2^(fecha-16)u.
            constante = x-2**(16+l)*a
            nucleo.append((l,-constante*pow(2,-16-l,3**qmax)%3**qmax))
        elif x%3:
            for d in range(1 if x%3==2 else 2,limite-k-f+2,2):
                pila.append((((x<<d)-1)//3,k+d,f-1))
    return nucleo


def alzar(x, m):
    return x | (x<<m) | (x<<(2*m))


def cobertura(nucleo, qmax):
    if nucleo is None:
        for q in range(qmax+1):
            yield (1<<3**q)-1
        return
    tabla = extensiones(qmax)
    mascara = 0
    yield 0
    for q in range(1,qmax+1):
        m = 3**q
        mascara = alzar(mascara, m//3)
        if nucleo:
            bits = bytearray((m+7)//8)
            for l,c in nucleo:
                for b in tabla[q,l]:
                    i = (b+c)%m
                    bits[i//8] |= 1<<(i%8)
            mascara |= int.from_bytes(bits,"little")
        yield mascara


def tres(a, fecha, qmax):
    w,y = sitio(a, fecha)
    assert y%3
    puntos = [(y,w+2),(y//3,w+1),(3*y+y%3,w+3)]
    return zip(*(cobertura(nucleos(a,fecha,z,e,qmax),qmax) for z,e in puntos))


def planos(base, qmax):
    # Número de extensiones vivas antiguas de cada resto módulo 3^q, en planos de bits.
    cortes = {qmax:[base]}
    for q in range(qmax-1,-1,-1):
        m = 3**q
        todo = (1<<m)-1
        nuevo = []
        # Suma por columnas, con propagación completa de acarreos.
        for i in range(3):
            acarreo = 0
            for k,bit in enumerate(cortes[q+1]):
                u = (bit>>(m*i))&todo
                if k==len(nuevo):
                    nuevo.append(0)
                v = nuevo[k]
                nuevo[k] = v^u^acarreo
                acarreo = (v&u)|(v&acarreo)|(u&acarreo)
            j = len(cortes[q+1])
            while acarreo:
                if j==len(nuevo):
                    nuevo.append(0)
                nuevo[j],acarreo = nuevo[j]^acarreo,nuevo[j]&acarreo
                j += 1
        cortes[q] = nuevo
        assert sum(b.bit_count()<<i for i,b in enumerate(nuevo)) == base.bit_count()
    return cortes


def contar(x, pesos):
    return sum((x&p).bit_count()<<i for i,p in enumerate(pesos))


def contraste(perfil, datos, qmax):
    signos = perfil.read_text().strip()
    assert qmax==14 and len(signos)==2**14
    c,i,d = list(tres(0,16,qmax))[-1]
    base = ((1<<3**qmax)-1) ^ (c|(i&d))
    assert base.bit_count()==3791597
    pesos = planos(base,qmax)
    print("Nivel ternario, coste 2^l, cantidad de restos de cruce")
    for clave, v in sorted(extensiones(qmax).items()):
        if v:
            print(*clave, len(v), len(set(v)))
    filas = 0
    with datos.open() as f:
        lector = csv.reader(f)
        next(lector)
        for a, signo in enumerate(signos):
            if signo in ".=":
                continue
            w,_ = sitio(a,30)
            for q,(c,i,d) in enumerate(tres(a,30,qmax)):
                fila = next(lector)
                assert fila[:4]==[str(a),signo,str(w),str(q)]
                todo = (1<<3**q)-1
                ambos = (i&d)&~c
                izq = i&~(c|d)
                der = d&~(c|i)
                libre = todo&~(c|i|d)
                clases = [c,ambos,izq,der,libre]
                assert sum(x.bit_count() for x in clases)==3**q
                totales = [x.bit_count()*3**(qmax-q) for x in clases]
                nuevos = [contar(x,pesos[q]) for x in clases]
                assert list(map(int,fila[4:]))==totales+nuevos, (fila,totales,nuevos)
                filas += 1
            assert (todo^base)&~(c|ambos)==0
    assert filas==1613*(qmax+1)
    print("Residuos ternarios vivos en 16",base.bit_count())
    print("Filas comprobadas con los diez conteos de cada una",filas)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesitan los controles de assert")
    p = ArgumentParser()
    p.add_argument("--perfil", type=Path, required=True)
    p.add_argument("--datos", type=Path, required=True)
    p.add_argument("--qmax", type=int, required=True)
    contraste(**vars(p.parse_args()))
