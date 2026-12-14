"""Clasificación exacta de índices para anticipar una cita dentro de cada fila."""

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path

from cotejar_tres_unos import caminar
from inicio_ternario import buscar, construir


def sitios_mayor(r, tope):
    """B_i, peso del mayor y su índice mínimo para v salidas impares tras 5."""
    p, s = caminar(r, 5)
    q = 3**(s+1)
    tabla = []
    for i in range(tope):
        v = max(0, i-5)
        k0 = (-(p+1)*pow(q, -1, 2**v)) % 2**v
        b, peso = caminar(r+96*k0, i)
        assert peso == (s+v if i >= 5 else caminar(r, i)[1])
        tabla.append((b, peso, k0))
    return tabla


def clasificar(r, tope):
    """Por palabra del visitante. Cada resultado da k=residuo mod 3^e."""
    mayor = sitios_mayor(r, tope)
    p, s = caminar(r, 5)
    q = 3**(s+1)
    for j in range(1, min(5, tope+1)):
        c, t = caminar(r, j)
        for i, (b, peso, _) in enumerate(mayor[:j]):
            e = t-peso
            z, resto = divmod(c-b, 2**(5-j)*3**(peso+1))
            if e > 0 and 3**e > 2**(j-i) and not resto:
                residuo = z*pow(2, i-j, 3**e) % 3**e
                assert residuo
                yield i, j, e, residuo, 0
    for j in range(5, tope+1):
        for l in range(2**(j-5)):
            c, t = caminar(p+q*l, j-5)
            for i, (b, peso, k0) in enumerate(mayor[:j]):
                e = s+t-peso
                if e < 1 or 3**e <= 2**(j-i):
                    continue
                z, resto = divmod(c-b, 3**(peso+1))
                if not resto:
                    residuo = (k0+z*pow(2, i-5, 3**e)) % 3**e
                    assert residuo
                    yield i, j, e, residuo, l


def union(clases, tope):
    """Unión de prefijos ternarios, sin enumerar los 3^tope índices."""
    vivos = {}
    cuenta = 0
    for _, _, e, c, _ in sorted(clases, key=lambda w: w[2]):
        if not any(c % 3**d in restos for d, restos in vivos.items()):
            vivos.setdefault(e, set()).add(c)
            cuenta += 3**(tope-e)
    return cuenta


def directos(p, g, tope):
    """Llegadas de un menor a P. Peso con multiplicidad y peso de la unión."""
    clases = []
    q = 3**g
    total = 0
    for d in range(1, tope+1):
        for l in range(2**d):
            y, t = caminar(p+q*l, d)
            if 3**t > 2**d and y % q == p % q:
                c = ((y-p)//q) % 3**t
                assert c
                clases.append((0, d, t, c, l))
                total += 3**(tope-t)
    return Fraction(total, 3**tope), Fraction(union(clases, tope), 3**tope)


def prueba_fisica(r, J, clase, clases):
    L = 4*J+24
    m, _, _, u, _, I, _, _ = construir(r, J, L, clase)
    k = (m-r)//96
    assert m >= 3**(J+1) and 5+u >= J+1
    reales = []
    for i, j, e, z, l in clases:
        if k % 3**e == z:
            y = caminar(m, i)[0]
            c, peso = caminar(r+96*l, j)
            t, resto = divmod(y-c, 2**max(0, 5-j)*3**(peso+1))
            assert t >= 0 and not resto
            a = r+96*(l+2**max(0, j-5)*t)
            assert a < m and caminar(a, j)[0] == y
            reales.append((i, j))
    primera = buscar(m, J+1, J)
    assert (primera[:2] if primera else None) == min(reales, default=None), (r, J, clase, primera, reales[:5])
    assert min(I, 5+u) > J


def enlace(r, testigo):
    i, j, e, c, l = testigo
    v = max(0, i-5)
    p, s = caminar(r, 5)
    q = 3**(s+1)
    resto = (-(p+1+q*c)*pow(q*3**e, -1, 2**v)) % 2**v
    k = c+3**e*resto
    b, S = caminar(r+96*k, i)
    a, W = caminar(r+96*l, j)
    t, rem = divmod(b-a, 2**max(0, 5-j)*3**(W+1))
    assert not rem and t >= 0
    l += 2**max(0, j-5)*t
    h, d = 2**v*3**e, 2**(v+j-i)
    x, y = 96*h//2**i, 96*d//2**j
    assert 0 <= l < k and 0 < d < h and 2**i*x == 96*h and 2**j*y == 96*d
    assert 3**S*x == 3**W*y
    for t in (0, 1, 3**20):
        assert caminar(r+96*(k+h*t), i)[0] == caminar(r+96*(l+d*t), j)[0]
    return i, j, k, l, h, d, x, y


def emitir(ruta, filas):
    with ruta.open("w", encoding="utf-8") as salida:
        print("import EnlacesInicio\nopen EnlacesInicio", file=salida)
        for r, (i, j, k, l, h, d, x, y) in filas:
            print(f"theorem fila{r} : Enlace {r} {i} {j} {k} {l} {h} {d} := by", file=salida)
            print(f"  exact testigo (x:={x}) (y:={y}) (by decide) (by decide +kernel)"
                  " (by decide) (by decide) (by decide +kernel)", file=salida)
            print(f"#print axioms fila{r}", file=salida)


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--tope", type=int, required=True)
    argumentos.add_argument("--exhaustivo", type=int, required=True)
    argumentos.add_argument("--lean", type=Path, required=True)
    opciones = argumentos.parse_args()
    tope, menor = opciones.tope, opciones.exhaustivo
    if not __debug__ or not 6 <= menor <= tope or tope < 17:
        raise ValueError("Se requieren aserciones, tope ≥17 y 6≤exhaustivo≤tope")
    filas = []
    histograma = Counter()
    print("tope", tope, "denominador", 3**tope, "contraste exhaustivo hasta", menor)
    print("r anticipados protegidos minimo_j i e resto mayor menor paso_mayor paso_menor")
    for r in range(1, 97):
        clases = list(clasificar(r, tope))
        assert clases
        testigo = min(clases, key=lambda w: (w[1], w[0], w[2], w[3]))
        i, j, e, c, _ = testigo
        datos = enlace(r, testigo)
        filas.append((r, datos))
        _, _, k, l, h, d, _, _ = datos
        histograma[j] += 1
        total = union(clases, tope)
        print(r, total, 3**tope-total, j, i, e, c, r+96*k, r+96*l, 96*h, 96*d)
        primeras = [w for w in clases if w[1] <= menor]
        assert union(primeras, menor) == sum(any(k % 3**w[2] == w[3] for w in primeras)
                                            for k in range(3**menor))
        J = tope-1
        for clase in (0, c, (c+1) % 3**tope, 3**tope-1):
            prueba_fisica(r, J, clase, clases)
        if r in (1, 27, 31, 63, 96):
            for clase in range(3**menor):
                prueba_fisica(r, menor-1, clase, primeras)
    emitir(opciones.lean, filas)
    print("Primer j con anticipo por número de filas", dict(sorted(histograma.items())))


if __name__ == "__main__":
    ejecutar()
