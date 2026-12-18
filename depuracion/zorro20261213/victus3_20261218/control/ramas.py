"""Extiende los pendientes individuales de G59 y verifica pendientes y extremos."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import csv

from sitios import p, x, paso, trayectoria, preimagen


def primero(t, plazo):
    inicio = p(t)
    assert list(trayectoria(inicio, 16))[-1] == x(t)
    w = 0
    for j, y in enumerate(trayectoria(x(t), plazo)):
        if preimagen(y) < inicio:
            inversa = int(y >= inicio)
            m = preimagen(y) if inversa else y
            pendiente = 2**inversa * 3**(13+w-inversa)
            assert 0 < m < inicio and 0 < pendiente < 589824 << j
            assert t < 1 << j
            if inversa:
                assert m % 2 and paso(m) == y and y % 3 == 2
            return j, w, inversa, y, m
        w += y % 2
    raise ValueError((t, plazo))


def sin_piloto(t, j, perfil):
    signo = perfil[t % 16384]
    if signo in ".=":
        return False
    if signo == "-":
        return True
    v = list(trayectoria(x(t), j))
    i = 14
    while v[i] % 3 == 2:
        i += 1
        assert i < j
    return v[i] % 2 == int(signo == "<")


def bordes(t, padres):
    lista = list(trayectoria(x(t), 59))
    for b in padres:
        otra = list(trayectoria(x(b), 59))
        pares = [(i, otra.index(y), y) for i, y in enumerate(lista) if y in otra]
        if pares:
            return (b, *pares[0])
    return None


def unir(grupo):
    faltan = set(grupo)
    cola = [min(grupo)]
    faltan.remove(cola[0])
    for padre in cola:
        for hijo in sorted(faltan):
            e = bordes(hijo, [padre])
            if e is not None:
                cola.append(hijo)
                faltan.remove(hijo)
                yield hijo, *e
    assert not faltan


def comprobar(origen, piloto, enlaces, destino, plazo, limite):
    perfil = (piloto/"datos/perfil_30.txt").read_text().strip()
    with (piloto/"datos/ramas_ipp.csv").open() as f:
        ipp = {int(l["t_mod_131072"]) for l in csv.DictReader(f)}
    grupos = defaultdict(list)
    with enlaces.open() as f:
        for linea in csv.reader(f):
            if linea[0] != "id":
                continue
            t, a, _, m = map(int, linea[1:])
            assert a < t and m >= p(a)
            grupos[a].append(t)
    listas = list(map(int, origen.read_text().splitlines()))
    assert listas == sorted(set(listas))
    assert 0 <= listas[0] and listas[-1] < 2**24
    assert len(listas) == 118676 and len(grupos) == 20
    print("sha256 lista", sha256(origen.read_bytes()).hexdigest())
    print("Tamaños de grupos", sorted(Counter(len(v)+1 for v in grupos.values()).items()))
    with (destino/"aristas.csv").open("w", newline="") as f:
        escribe = csv.writer(f, lineterminator="\n")
        escribe.writerow(["hijo","vecino","i_hijo","j_vecino","sitio"])
        for a, cola in sorted(grupos.items()):
            escribe.writerows(unir([a]+cola))
    resumen = Counter()
    cubiertas = Counter()
    with (destino/"raices.csv").open("w",newline="") as f:
        escribe = csv.writer(f, lineterminator="\n")
        escribe.writerow(["a","tamano","j","w","inversa","y","m","fuera_binario"])
        for a in listas:
            j, w, inv, y, m = primero(a, limite)
            assert j > plazo
            assert a % 131072 not in ipp
            fuera = sin_piloto(a, j, perfil)
            resumen[j,w,inv,int(fuera)] += 1
            if a in grupos:
                escribe.writerow([a,len(grupos[a])+1,j,w,inv,y,m,int(fuera)])
                cubiertas[inv, fuera] += 1
            if a == 8670:
                assert (j,w,inv,y,m,fuera) == (74,46,1,6485918447,4323945631,True)
    assert sum(cubiertas.values()) == len(grupos)
    with (destino/"histograma.csv").open("w",newline="") as f:
        escribe = csv.writer(f, lineterminator="\n")
        escribe.writerow(["j","w","inversa","fuera_binario","cantidad"])
        for clave, total in sorted(resumen.items()):
            escribe.writerow([*clave,total])
    print("Primeros índices por reloj desde X", min(k[0] for k in resumen), max(k[0] for k in resumen))
    print("Casos por (inversa, fuera de piloto binario)")
    print("Raíces de grupos no triviales", sorted(cubiertas.items()))
    print("Tabla de casos individuales")
    for i in (0,1):
        for fuera in (0,1):
            fila = [(n, j) for (j,w,c,b),n in resumen.items() if i == c and b == fuera]
            cantidad = sum(n for n,j in fila)
            peso = sum(Fraction(n,2**j) for n,j in fila)
            print(i,fuera,cantidad,"peso",peso)
    print("La contribución neta frente al piloto ternario necesita además su factor de supervivencia.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesita assert")
    parser = ArgumentParser(description=__doc__)
    for opcion in ("origen","piloto","enlaces","destino"):
        parser.add_argument("--"+opcion,type=Path,required=True)
    parser.add_argument("--plazo",type=int,required=True)
    parser.add_argument("--limite",type=int,required=True)
    opciones = parser.parse_args()
    comprobar(**vars(opciones))
