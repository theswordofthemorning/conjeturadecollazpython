"""Comparar por dos procedimientos las primeras visitas al permutar dos imágenes."""
from argparse import ArgumentParser
from pathlib import Path
import csv


def paso(z):
    return (3*z+1)//2 if z % 2 else z//2


def pasos(f, x, n):
    r = [x]
    for _ in range(n):
        r.append(f(r[-1]))
    return r


def afines(x, n):
    a = 1
    b = 0
    r = [x]
    for i in range(n):
        if ((a*x+b) >> i) % 2:
            a *= 3
            b = 3*b+(1 << i)
        assert (a*x+b) % (2 << i) == 0
        r.append((a*x+b) >> (i+1))
    return r


def orbita(f, x):
    fechas = {}
    for i in range(10000):
        if x in fechas:
            return fechas, i-fechas[x]
        fechas[x] = i
        x = f(x)
    raise RuntimeError('No hubo repetición en el margen del piloto')


def reloj(f, limite):
    todos = set()
    fechas = [None]
    for x in range(1, limite+1):
        camino, _ = orbita(f, x)
        fechas.append(next((t for z, t in camino.items() if z in todos), None))
        todos.update(camino)
    return fechas


def ascendientes(z):
    yield 2*z
    if z % 3 == 2:
        yield (2*z-1)//3


def fronteras(x, v, w, duracion, plazos):
    # El segundo método crece hacia atrás, con tope de pasos y poda
    # a los sitios que caben en una ruta desde un menor.
    cotas = [x-1]
    for _ in range(plazos):
        cotas.append((3*cotas[-1]+1)//2)
    r = []
    z = x
    for _ in range(duracion+1):
        s = {z}
        d = None
        for t in range(plazos+1):
            if any(0 < y < x for y in s):
                d = t
                break
            if t < plazos:
                s = {w if y == v else v if y == w else y for a in s
                     if a <= cotas[plazos-t] for y in ascendientes(a)}
        r.append(d)
        z = paso(w if z == v else v if z == w else z)
    return r


def piloto(destino):
    casos = [(27, 5, 30), (1200991791, 103, 185)]
    with (destino/'ejemplos.csv').open('w', newline='') as f:
        escritor = csv.writer(f, lineterminator='\n')
        escritor.writerow('b,i,j,u,v,w,Tv,Tw,periodo,H_T'.split(','))
        for b, i, j in casos:
            r = pasos(paso, b, j)
            assert r == afines(b, j) and len(r) == len(set(r))
            u = r[i]
            v = r[j]
            w = 4*u+1
            assert v % 2 == u % 2 == 1 and w not in r
            assert paso(w) == 4*paso(u) and min(paso(v), paso(w)) > max(v, w)
            assert {paso(w), 2*paso(u)}.isdisjoint(r)

            def g(z):
                return paso(w) if z == v else paso(v) if z == w else paso(z)

            ruta, periodo = orbita(g, b)
            assert periodo == j-i+2 and list(ruta)[:j+1] == r
            assert pasos(g, v, periodo)[-1] == v
            if b == 27:
                h = reloj(paso, b)[-1]
                assert h == 59 and reloj(g, b)[-1] is None
                assert all(orbita(paso, x) == orbita(g, x) for x in range(1, b))
            else:
                citas = Path(__file__).resolve().parents[1]/'evidencia/primerGlobal/citas.csv'
                with citas.open(newline='') as c:
                    fila = next(z for z in csv.DictReader(c) if int(z['x']) == b)
                h = int(fila['j'])
                assert h == 397 and int(fila['y']) < b
                assert (afines(b, h)[-1] == int(fila['z']) ==
                        pasos(paso, int(fila['y']), int(fila['d']))[-1])
                assert (v-w) % 64 == 0 and 10000*abs(v-w) < 21*min(v, w)
            escritor.writerow([b, i, j, u, v, w, paso(v), paso(w), periodo, h])


def control(destino):
    n, k, l = 1024, 32, 10
    with (destino/'cambios.csv').open('w', newline='') as f:
        escritor = csv.writer(f, lineterminator='\n')
        escritor.writerow('v,w,umbral,cambios_H,primero,ultimo,consultas,cambios_con_plazo'.split(','))
        datos = {}
        for v, w in [(0, 0), (283, 285), (53, 61), (215, 253), (1, 3), (7, 9)]:
            def g(z):
                return paso(w) if z == v else paso(v) if z == w else paso(z)

            h = reloj(g, n)
            entradas = {}
            rectangulos = []
            for x in range(1, n+1):
                ruta = pasos(g, x, k)
                plazos = [entradas.get(z) for z in ruta]
                assert plazos == fronteras(x, v, w, k, l)
                minimo = l+1
                lista = []
                for i, z in enumerate(ruta):
                    if plazos[i] is not None:
                        minimo = min(minimo, plazos[i])
                    lista.append(minimo)
                    if i <= l:
                        entradas[z] = min(i, entradas.get(z, l+1))
                rectangulos.append(lista)
            if v == 0:
                datos = h, rectangulos
                continue
            techo = max(paso(v), paso(w))
            cambios = [x for x in range(1, n+1) if h[x] != datos[0][x]]
            assert all(x <= techo for x in cambios) and datos[1][techo:] == rectangulos[techo:]
            coste = sum(abs(i-j) for a, b in zip(datos[1], rectangulos) for i, j in zip(a, b))
            escritor.writerow([v, w, techo, len(cambios), min(cambios, default=''),
                                max(cambios, default=''), n*(k+1)*(l+1), coste])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    op = p.parse_args()
    op.destino.mkdir(exist_ok=False)
    piloto(op.destino)
    control(op.destino)
