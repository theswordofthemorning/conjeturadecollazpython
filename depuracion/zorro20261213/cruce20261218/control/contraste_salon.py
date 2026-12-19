"""Otro control del salón. Usa C, paridades y programación dinámica.

Para los tamaños pequeños coteja todas las columnas, incluso ventanas
solapadas. Para las dos ramas del piloto mayor cruza cada primer reloj
del 1 mediante saltos binarios, con agregados por grupo.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def paso(x):
    return x//2 if x % 2 == 0 else 3*x+1


def atajo(x):
    y = paso(x)
    return y if x % 2 == 0 else paso(y)


def fases():
    salida = {}
    for x in (-1, -5, -17):
        while x not in salida:
            salida[x] = atajo(x)
            x = salida[x]
    return salida


def recorrido(a, k, limite):
    xs = [a]
    fecha = None
    baja = None
    for j in range(1, limite+1):
        y = atajo(xs[-1])
        xs.append(y)
        if baja is None and y < a:
            baja = j
        if fecha is None and y == 1:
            fecha = j
        if fecha and j >= 2*k:
            return xs, baja, fecha
    raise ValueError(a)


def medir(xs, sucesor):
    n = len(xs)
    optimo = [n+1]*n + [0]
    marcas = {d:set() for d in (6, 12)}
    altas = dict.fromkeys(sucesor, 0)
    res = Counter(pasos=n, impares=sum(y % 2 for y in xs), suma_larga=0)
    for i in range(n-1, -1, -1):
        altas = {g: (1+altas[h] if g % 2 == xs[i] % 2 else 0) for g,h in sucesor.items()}
        largo = max(altas.values())
        res["suma_larga"] = max(largo, res["suma_larga"])
        optimo[i] = min(1+optimo[j] for j in range(i+1,i+largo+1))
        for d, indices in marcas.items():
            if largo >= d:
                res["copias"+str(d)] += 1
                indices.update(range(i, i+largo))
    res["tramos"] = optimo[0]
    for d, indices in marcas.items():
        res["union"+str(d)] = len(indices)
        res["ventanas"+str(d)] = max(0,n+1-d)
    return res


def originales(familia, t):
    if familia == "fila19":
        q = 24*t+19
        return 4*q-2, 4*q-1, 0
    if familia == "piloto":
        n = 212383+9*(t << 16)
        return n-1, n, 0
    d = int(familia.removeprefix("centro"))
    return t, 3*(t+d)+2, 1


def comparar(datos, bits, limite, B, sucesor):
    casos = 0
    for familia in sorted({r["familia"] for r in datos}):
        totales = {}
        for t in range(1 << bits, 2 << bits):
            x, y, delta = originales(familia, t)
            k = x.bit_length()-1
            a, b = recorrido(x,k,limite), recorrido(y,k,limite)
            reunion = next((j for j in range(k+1) if a[0][j] == b[0][j]), 0)
            g = abs(sum(u % 2 for u in a[0][:k])-sum(u % 2 for u in b[0][:k])-delta)
            if reunion:
                assert g == 0
                grupo = "primera" if 2*reunion <= k else "segunda"
            else:
                grupo = "lejos" if g>B else "cerca"
                assert max(a[0][k],b[0][k]) > 3**B * min(a[0][k],b[0][k]) or g <= B
            for lado, (xs,baja,tau) in enumerate((a,b)):
                for ventana, lista in [("antes",xs[:k]), ("despues",xs[k:2*k]), ("ruta",xs[:tau])]:
                    proy = totales.setdefault((grupo,lado,ventana),Counter())
                    r = medir(lista, sucesor)
                    proy.update(r)
                    proy.update(dict(casos=1, suma_K=k, suma_reunion=reunion, suma_desnivel=g,
                                      baja_K=int(baja<=k), llega_2K=int(tau<=2*k),
                                      suma_baja=baja, suma_llega=tau))
                    proy["maxima"] = max(proy["maxima"], r["suma_larga"])
                    if tau > proy["max_llega"]:
                        proy["max_llega"], proy["t_max"] = tau,t
            casos += 1
        filas = [r for r in datos if r["familia"]==familia and int(r["bits_t"])==bits]
        assert len(filas)==24
        for r in filas:
            p = totales.get((r["grupo"],int(r["lado"]),r["ventana"]), Counter())
            assert int(r["B"])==B
            for clave in list(r)[6:]:
                assert int(r[clave])==p[clave], (r,clave,p)
    print("Parejas con cotejo completo para", bits, "bits libres", casos)


def saltos(d):
    tabla = []
    for r in range(1 << d):
        y = r
        factor = 1
        for j in range(d):
            if y % 2:
                factor *= 3
            y = atajo(y)
        tabla.append((factor,y))
    tiempos = [0,0]
    for a in range(2, 1 << d):
        y = a
        j = 0
        while y >= a:
            y = atajo(y)
            j += 1
            if j > 2048:
                raise ValueError(a)
        tiempos.append(j+tiempos[y])
    return tabla, tiempos


def piloto(datos, bits, limite, B, d):
    tabla, tiempos = saltos(d)

    def avanzar(y):
        m,n = tabla[y % len(tabla)]
        return m*(y >> d)+n

    def fecha(y):
        i = 0
        while y >= len(tabla):
            # En menos de d pasos, y se mantiene mayor que uno.
            y = avanzar(y)
            i += d
            assert i <= limite
        return i+tiempos[y]

    def nivel(y, k):
        f = 1
        while k >= d:
            f *= tabla[y % len(tabla)][0]
            y = avanzar(y)
            k -= d
        for _ in range(k):
            if y % 2:
                f *= 3
            y = atajo(y)
        return y, f

    grupos = {}
    for t in range(1 << bits, 2 << bits):
        a,b,_ = originales("piloto",t)
        k = a.bit_length()-1
        x,f = nivel(a,k)
        y,g = nivel(b,k)
        if x==y:
            assert f==g
            grupo = "primera" if nivel(a,k//2)[0]==nivel(b,k//2)[0] else "segunda"
        else:
            grupo = "lejos" if max(f,g)>min(f,g)*3**B else "cerca"
            assert grupo=="cerca" or max(x,y)>min(x,y)*3**B
        for lado,z in enumerate((a,b)):
            r = grupos.setdefault((grupo,lado),Counter())
            v = fecha(z)
            assert v <= limite
            r.update(dict(casos=1,suma_llega=v,llega_2K=int(v<=2*k)))
            if r["max_llega"] < v:
                r["max_llega"],r["t_max"] = v,t
    filas = [r for r in datos if r["familia"]=="piloto" and int(r["bits_t"])==bits
             and r["ventana"]=="antes"]
    assert len(filas)==8
    for r in filas:
        gr = grupos.get((r["grupo"],int(r["lado"])), Counter())
        assert int(r["B"])==B
        for clave in ("casos","suma_llega","llega_2K","max_llega","t_max"):
            assert int(r[clave])==gr[clave], (r,clave,gr)
    print("Piloto con reloj de primera visita contrastado", 2 << bits, "orígenes")
    for gr, r in sorted(grupos.items()):
        print(*gr, r["casos"],r["suma_llega"],r["max_llega"],r["t_max"])


def padres(archivo):
    valores = [int(linea.split()[0]) for linea in archivo.read_text().splitlines()]
    assert len(set(valores))==len(valores)==6800
    fuera = []
    juntas = Counter()
    for r in valores:
        u,v,w = r-1,r,3*r+2
        dv,dw = 0,1
        fecha = None
        for j in range(1,17):
            dv += v % 2
            dw += w % 2
            u,v,w = map(atajo,(u,v,w))
            if fecha is None and v==w and dv==dw:
                fecha = j
        assert u != v
        if fecha is None:
            fuera.append(r)
        else:
            juntas[fecha] += 1
    assert sorted(fuera)==sorted(r for r in valores if (r+1)%32768==0)
    print("Vecinos anteriores separados", len(valores))
    print("Reunión con 3n+2", sum(juntas.values()))
    print("Fechas", sorted(juntas.items()))
    print("Restos sin reunión en 16", *sorted(fuera))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--todos", type=int, nargs="+", required=True)
    p.add_argument("--piloto", type=int, required=True)
    p.add_argument("--B", type=int, required=True)
    p.add_argument("--limite", type=int, required=True)
    p.add_argument("--salto", type=int, required=True)
    op = p.parse_args()
    with op.tabla.open() as f:
        datos = list(DictReader(f))
    assert 1<=op.salto<=16 and op.B>=0
    padres(Path(__file__).resolve().parents[2]/"padres_tres_20261215.txt")
    for bits in op.todos:
        comparar(datos,bits,op.limite,op.B,fases())
    piloto(datos,op.piloto,op.limite,op.B,op.salto)
