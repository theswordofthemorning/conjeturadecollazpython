"""Encerrar el peso del reloj uno después de 46 por dos recorridos."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import csv


def lectura(ruta):
    with ruta.open(encoding="utf-8") as origen:
        grupos = {}
        for fila in csv.DictReader(origen):
            w, z, s = (int(fila[k]) for k in ("w", "z", "s"))
            a = int(fila["resto"]) - int(fila["cinco"])
            assert w >= 30 and w+s >= 31 and a > 0 and (w, z, s) not in grupos
            grupos[w, z, s] = a
    assert len(grupos) == 62 and sum(grupos.values()) == 5536717434495277599-58847847009
    return grupos


def fisico(grupos, topes):
    # s=2 indica que ya se leyó el signo. Mientras se espera en
    # resto dos, cada bit cuesta la mitad. En uno se lee s sin coste.
    pendientes = grupos
    ganan = pierden = 0
    tres = [3**i for i in range(47+max(topes))]
    for k in range(max(topes)+1):
        nuevos = defaultdict(int)
        ganan *= 2
        pierden *= 2
        b = 1 << (46+k)
        for (w, z, s), c in pendientes.items():
            if tres[w] < b:
                assert s == 2
                pierden += c
            elif z == 1 and 2*tres[w] < 3*b:
                assert s == 2
                ganan += c
            elif z == 0 and s != 2:
                nuevos[w+s, 1, 2] += 2*c
            else:
                nuevos[w, 1-z, s] += c
                nuevos[w+1, 1, s] += c
        if k in topes:
            resto = sum(nuevos.values())//2
            assert ganan+pierden+resto == (sum(grupos.values()) << k)
            yield k, ganan, resto
        pendientes = nuevos


def letras(grupos, K):
    # Se conserva v=w+s, que crece justo con la nueva letra.
    # En cada fila se almacenan los éxitos y las ramas aún altas.
    # Los estados van por v, luego por el caso (resto-1, signo).
    minimo = 30
    actual = []
    for k in reversed(range(K+1)):
        j = 46+k
        fila = []
        while 3**minimo > 2**j and minimo:
            minimo -= 1
        while 3**(minimo+1) < 2**j:
            minimo += 1
        h = minimo+1
        cabe = 3**(h-1) < 2**(j-1)
        completo = 1 << (K-k)
        for v in range(30, 48+k):
            cuatro = []
            for z, s in ((0,0), (0,1), (1,0), (1,1)):
                if v-s < h:
                    r = 0, 0
                elif z and v-s == h and cabe:
                    r = completo, 0
                elif k == K:
                    r = 0, 1
                else:
                    if z == 0:
                        iz = actual[v-30][2]
                        de = actual[v-29][3]
                    else:
                        iz = actual[v-30][s]
                        de = actual[v-29][2+s]
                    r = iz[0]+de[0], iz[1]+de[1]
                cuatro.append(r)
            fila.append(cuatro)
        actual = fila
    g = l = 0
    for (w, z, s), masa in grupos.items():
        x, y = actual[w+s-30][2*z+s]
        g += masa*x
        l += masa*y
    return g, l


def intervalo(n, r, d):
    base = 10**18
    def mostrar(a):
        return f"{a//base},{a%base:018d}"
    return "["+mostrar(n*100*base//d)+", "+mostrar(((n+r)*100*base+d-1)//d)+"]"


def medir(tabla, topes, detalle):
    g = lectura(tabla)
    carga = sum(g.values())
    N = 589824*2**31*3**14
    a = dict((k, (b, c)) for k, b, c in fisico(g, topes))
    print("Unidades pendientes", carga, "sobre", N)
    with detalle.open("w", encoding="utf-8") as f:
        print("k,aciertos,vivos", file=f)
        for k in sorted(topes):
            b, c = letras(g, k)
            assert (b, c) == a[k] and 0 <= b <= b+c <= carga << k
            print(k, b, c, sep=",", file=f)
            print(k, "Reloj uno en el resto", intervalo(b, c, carga<<k),
                  "Piso global", intervalo(((N-carga)<<k)+b, c, N<<k))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--topes", type=int, nargs="+", required=True)
    p.add_argument("--detalle", type=Path, required=True)
    o = p.parse_args()
    assert min(o.topes) >= 0
    medir(o.tabla, set(o.topes), o.detalle)
