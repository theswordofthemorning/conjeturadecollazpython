"""Control por términos de palabras. No recurre a la tabla de máximos de igualdades."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import csv


MODULO = 9*2**16
TRES = [3**i for i in range(48)]


def paso(z):
    return (3*z+1)//2 if z%2 else z//2


def recorrido(n, largo):
    palabra = ""
    for _ in range(largo):
        palabra += "I" if n%2 else "P"
        n = paso(n)
    return palabra, n


@lru_cache(None)
def estado(n):
    palabra, y = recorrido(n, 16)
    return palabra.count("I"), y


def tabla_legal():
    # Por cada peso y resto guardamos el menor reloj con ganancia >1.
    tabla = [dict() for _ in range(21)]
    potencias = [[pow(2, -k, TRES[w]) for k in range(21)] for w in range(21)]

    def poner(k, w, aditivo):
        if TRES[w] > 1 << k:
            c = aditivo * potencias[w][k] % TRES[w]
            if k < tabla[w].get(c, 21):
                tabla[w][c] = k
        if k < 20:
            poner(k+1, w, aditivo)
            poner(k+1, w+1, 3*aditivo + (1 << k))

    poner(0, 0, 0)
    return tabla


def mejora(tabla, y, w, j, d):
    if TRES[w] < 1 << j:
        return True
    for r in range(1, d+1):
        k = tabla[r].get(y % TRES[r])
        if k is not None and TRES[r] << j > TRES[w] << k:
            return True
    return False


def exterior(tabla, padres):
    contador = Counter()
    restantes = set()
    for a in range(2**16):
        w, z = estado(a)
        if w < 11:
            contador["centro por caída"] += 9
            continue
        for i in range(9):
            y = z+TRES[w]*i
            c = y%3
            assert c
            if mejora(tabla, y, w, 16, w+2):
                contador["centro por inversión"] += 1
            elif (mejora(tabla, y//3, w-1, 16, w+1)
                  and mejora(tabla, 3*y+c, w+1, 16, w+3)):
                contador["dos lados"] += 1
            else:
                restantes.add(a+2**16*i)
    assert restantes == set(padres) and sum(contador.values()) == MODULO-len(padres)
    print("Pendientes por precio estricto en 16", len(restantes), sorted(contador.items()))


def trasladar(a, letras):
    w, y = estado(a)
    e = b = 0
    for k, letra in enumerate(letras):
        if letra == "I":
            e = 3*e + (1 << k)
            b += 1
    modulo = 1 << len(letras)
    v = -(TRES[b]*y+e)*pow(TRES[w+2+b], -1, modulo) % modulo
    n = a+MODULO*v
    assert recorrido(recorrido(n,16)[1], len(letras))[0] == letras
    return n, v


def resultado(tabla, a, letras, d):
    n, _ = trasladar(a, letras)
    palabra, y = recorrido(n, 16)
    w = palabra.count("I")
    if mejora(tabla, y, w, 16, d):
        return 16
    for j, letra in enumerate(letras, 17):
        assert (letra == "I") == bool(y%2)
        w += y%2
        y = paso(y)
        if mejora(tabla, y, w, j, d):
            return j
    return None


def diferencias(tabla, evidencia, detalle, grupos):
    contrastes = set()
    with (evidencia/"diferencias.csv").open() as f:
        for d, w, a, b, letras in list(csv.reader(f))[1:]:
            d, w, a, b = map(int, (d,w,a,b))
            for x in (a,b):
                peso, y = estado(x)
                assert w == peso and detalle[d,w,y%TRES[d]] == x
            letras = "" if letras == "-" else letras
            cortes = {resultado(tabla, x, letras, d) for x in (a,b)}
            assert cortes == {None, 16+len(letras)}
            contrastes.add((d,w,min(a,b),max(a,b)))
    for (d,w), claves in grupos.items():
        assert len(claves) <= 100
        for a in claves:
            for b in claves:
                if a < b:
                    assert (d,w,a,b) in contrastes
    print("Pares de grupos distintos a peso fijo comprobados",len(contrastes))


def comprobar_grupos(evidencia, padres):
    detalle = {}
    grupos = defaultdict(dict)
    with (evidencia/"grupos.csv").open() as f:
        for d,w,c,a,k in list(csv.reader(f))[1:]:
            d,w,c,a,k = map(int,(d,w,c,a,k))
            assert (d,w,c) not in detalle
            detalle[d,w,c] = a
            assert grupos[d,w].setdefault(a,k) == k
    niveles = {}
    with (evidencia/"esquema.csv").open() as f:
        for fila in list(csv.reader(f))[1:]:
            d,*otras = map(int,fila)
            niveles[d] = otras
    assert set(niveles) == set(range(1,14))
    for d in niveles:
        celdas = set()
        conteo = defaultdict(list)
        for a in padres:
            w, y = estado(a)
            clave = (d,w,y%TRES[d])
            celdas.add(clave)
            conteo[w,detalle[clave]].append(a)
        for (w,a),v in conteo.items():
            assert a == v[0] and len(v) == grupos[d,w][a]
        assert sum(len(grupos[d,w]) for w in range(11,17)) == len(conteo)
        assert set(k for k in detalle if k[0]==d) == celdas
        iguales = next(v for v in conteo.values() if 212383 in v)
        assert niveles[d] == [len(grupos[d,w]) for w in range(11,17)] + [
            len(celdas),len(conteo),len(iguales)]
        k, c = (1,2) if d<=9 else (6,362)
        assert iguales == [a for a in padres if estado(a)[0]==11 and estado(a)[1]%TRES[k]==c]
    return detalle, grupos, iguales


def comparar_grupo(tabla, w, conjunto, d, k):
    # Comparar los actos del piloto por cada palabra viable que aún puede distinguir.
    # Al contar d-k impares la entrada se olvida en los d dígitos observados.
    assert len({v%TRES[k] for v in conjunto}) == 1
    numero = 0

    def visitar(j, u, ys):
        nonlocal numero
        if u>=d-k or TRES[w+u] < 1<<j:
            return
        viven = [not mejora(tabla,y,w+u,j,d) for y in ys]
        numero += len(viven)
        assert all(viven) or not any(viven)
        if any(viven):
            visitar(j+1, u, {(y + (y%2)*TRES[d])//2 for y in ys})
            visitar(j+1, u+1, {((3*y+1)*pow(2,-1,TRES[d])) % TRES[d] for y in ys})

    visitar(16,0,conjunto)
    return numero


def rama(tabla, piloto, iguales, salida):
    perfil=(piloto/"datos/perfil_30.txt").read_text().strip()
    with salida.open("w", newline="") as f:
        escritor = csv.writer(f,lineterminator="\n")
        escritor.writerow(["a","X","v","n","m","constante","sitio"])
        for a in iguales:
            n, v = trasladar(a,"PIPIIPI")
            assert resultado(tabla,a,"PIPIIPI",9) is None
            assert resultado(tabla,a,"PIPIIPI",10) == 23
            _, y = recorrido(n,23)
            m = y
            palabra = "IIIIIIIPIPPIIPP"
            for letra in reversed(palabra):
                if letra=="I":
                    assert m%3==2
                    m=(2*m-1)//3
                else:
                    m*=2
            assert recorrido(m,15)==(palabra,y) and 0<m<n
            assert MODULO*128==2**23*9 and 71663616==2**15*3**7
            assert TRES[15]*9 == TRES[10]*3**7
            escritor.writerow([a,estado(a)[1],v,n,m,256*m-243*n,y])
            if a==212383:
                assert v==63 and n==37371295 and m==35473535 and y==63924464
                assert len(perfil)==16384 and set(perfil[v::128])=={"."}
                print("Piloto",a,"índice",v,"m",m,"n",n,"sitio",y)
    assert resultado(tabla,91,"PIPIIPI",10) is None
    print("Misma palabra PIPIIPI y ganancia inversa a profundidad diez en",len(iguales),"padres")


def ejecutar(archivo, evidencia, piloto, salida):
    padres = [int(x.split()[0]) for x in archivo.read_text().splitlines()]
    assert len(padres)==6800 and padres==sorted(set(padres))
    tabla=tabla_legal()
    exterior(tabla,padres)
    detalle,grupos,iguales=comprobar_grupos(evidencia,padres)
    diferencias(tabla,evidencia,detalle,grupos)
    por_grupo = defaultdict(set)
    for (d,w,c), a in detalle.items():
        por_grupo[d,w,a].add(c)
    for d in range(1,14):
        decisiones = 0
        for (prof,w,a), conjunto in por_grupo.items():
            if prof != d:
                continue
            k = 0
            while k<d and len({v%TRES[k+1] for v in conjunto})==1:
                k += 1
            decisiones += comparar_grupo(tabla,w,conjunto,d,k)
        numero = sum(1 for clave in por_grupo if clave[0]==d)
        print("Profundidad",d,"grupos",numero,"decisiones internas",decisiones)
    rama(tabla,piloto,iguales,salida)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Ejecutar con verificaciones activas")
    p = ArgumentParser()
    for nombre in ("archivo","evidencia","piloto","salida"):
        p.add_argument("--"+nombre, type=Path, required=True)
    ejecutar(**vars(p.parse_args()))
