"""Primera entrada en y=3x+11 con x=20 módulo 27. Certificado y conteo de ventanas."""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path

from control_franjas import construir, hijos, tapado
from control_reinicios import paso


INICIO = (2, 4, 17)
META = (0, 11, 20)
LONGITUD = 18


def salidas(tabla, clave, banda):
    z, c, resto = clave
    for j, d, u, v, a in hijos(z, c, *banda):
        if not tapado(tabla, j, d, u, v):
            yield a, (j, d, (14*(3**a*resto+a)) % 27), (u, v)


def encerrar(tabla):
    bandas = {INICIO: (1140, 1141)}
    cola = deque([INICIO])
    while cola:
        clave = cola.popleft()
        for _, siguiente, (u, v) in salidas(tabla, clave, bandas[clave]):
            if siguiente == META:
                continue
            l, r = bandas.get(siguiente, (4251, 0))
            if u < l or r < v:
                bandas[siguiente] = min(l, u), max(r, v)
                cola.append(siguiente)
    return bandas


def sucesores(tabla, bandas):
    # Contraste con T sobre enteros. La terna fija x módulo 27, y el bit
    # decide x módulo 54. El denominador 3^(z-1) divide a 27 si z≥1.
    grafo = {}
    for clave, banda in bandas.items():
        z, c, t = clave
        assert 0 <= z <= 4 and c > 0 and (z, c) != (1, 1)
        aristas = {}
        for a, siguiente, (u, v) in salidas(tabla, clave, banda):
            x = 5400+t+27*((a-t) % 2)
            y = 3*x+c if z == 0 else (x+c)//3**(z-1)
            assert x % 2 == a and (z == 0 or 3**(z-1)*y == x+c)
            j = z+x % 2-y % 2
            b, e = paso(x), paso(y)
            assert siguiente == (j, e-3*b if j == 0 else 3**(j-1)*e-b, b % 27)
            if siguiente == META:
                assert v <= 761
                print("Entrada en la meta", clave, a, (u, v))
            else:
                l, r = bandas[siguiente]
                assert l <= u <= v <= r
            aristas[a] = siguiente
        grafo[clave] = aristas
    return grafo


def distancias(grafo):
    reloj = {INICIO: 0}
    cola = [INICIO]
    for clave in cola:
        for hijo in grafo[clave].values():
            if hijo not in reloj:
                reloj[hijo] = reloj[clave]+1
                if hijo != META:
                    cola.append(hijo)
    assert reloj[META] == 7 and set(cola) == grafo.keys()
    print("Pasos mínimos desde 21", reloj[META])
    return reloj


def ventanas(grafo):
    # Cada camino de longitud L desde una fila fija un resto módulo 27·2^L.
    # La programación dinámica se coteja reconstruyendo los enteros por bits.
    cuentas = dict.fromkeys(grafo, 1)
    vectores = {k: [1] for k in grafo}
    for _ in range(LONGITUD):
        cuentas = {k: sum(cuentas.get(h, 0) for h in aristas.values())
                   for k, aristas in grafo.items()}
        for clave in grafo:
            vectores[clave].append(cuentas[clave])
    for clave in grafo:
        capa = [(clave, clave[2], clave[2], 27)]
        for i in range(LONGITUD):
            nueva = []
            for estado, r, x, pendiente in capa:
                for bit in (0, 1):
                    y = x+pendiente*bit
                    hijo = grafo[estado].get(y % 2)
                    if hijo in grafo:
                        assert paso(y) % 27 == hijo[2]
                        nueva.append((hijo, r+bit*(27 << i), paso(y), pendiente*3**(y % 2)))
            capa = nueva
        assert len({r for _, r, _, _ in capa}) == len(capa) == cuentas[clave]
    total = sum(cuentas.values())
    modulo = 27 << LONGITUD
    assert total == 77317 and modulo == 7077888
    # Para r ≥ R, 21+18+total*(1+10*r/modulo) < r/5.
    minimo = 1989627
    assert 5*((21+LONGITUD+total)*modulo+10*total*minimo) < minimo*modulo
    assert 17*16 < 2*15*10 and 761*16*16 < 500*15*27
    print("Longitud, módulo, pares (fila, resto)", LONGITUD, modulo, total)
    return vectores


def bordes():
    # En x=27s+20 el visitante vale 16s+11. Se comprueban tres valores
    # del parámetro de una clase que alcanza el mínimo del reloj.
    n = 253647867
    for t in (0, 1, 2**80):
        x = n+t*2**28
        y = x+1
        p = q = 0
        for i in range(29):
            if i == 21:
                assert (p, q, x % 27) == (14, 13, 17) and 3*y == x+4
            if i == 28:
                assert q == p+1 and y == 3*x+11 and x % 27 == 20
                assert x == 366078251+3**18*t
                break
            assert i == 0 or p != q or y != x+1
            assert q != p+1 or y != 3*x+11 or x % 27 != 20
            p, q = p+x % 2, q+y % 2
            x, y = paso(x), paso(y)
        m = 16*(x//27)+11
        assert m == 216935259+229582512*t < n+t*2**28
        for a in (1, 1, 0, 1):
            assert m % 2 == a
            m = paso(m)
        assert m == x
    print("Visita en 28 verificada en tres representantes")


def fuente(bandas, reloj, vectores):
    lineas = [
        "/- Generado por control_visita.py. Alturas en unidades de n/500. -/",
        "import PrefijoVecinas", "namespace Franjas",
        "structure Casilla where", "  z : Nat", "  c : Nat", "  t : Nat",
        "  r : Banda", "  pasos : Nat", "def casillas : List Casilla := ["]
    filas = [f"  ⟨{z},{c},{t},({l},{r}),{reloj[z,c,t]}⟩"
             for (z, c, t), (l, r) in sorted(bandas.items())]
    lineas += [",\n".join(filas)+"]",
               "-- Primer código de la fila y cuentas para longitudes de 0 a 18.",
               "def codigos : Nat → Nat → Nat → Banda × Nat × List Nat"]
    base = 0
    for (z, c, t), cuentas in sorted(vectores.items()):
        lineas.append(f"  | {z}, {c}, {t} => ({bandas[z,c,t]}, {base}, {cuentas})")
        base += cuentas[-1]
    return "\n".join(lineas+["  | _, _, _ => ((0,0), 0, [])", "end Franjas", ""])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--salida", type=Path, required=True)
    args = parser.parse_args()
    tabla = construir()
    bandas = encerrar(tabla)
    grafo = sucesores(tabla, bandas)
    print("Filas y flechas incluyendo la meta", len(bandas), sum(map(len, grafo.values())))
    reloj = distancias(grafo)
    vectores = ventanas(grafo)
    bordes()
    args.salida.write_text(fuente(bandas, reloj, vectores), encoding="utf-8")
