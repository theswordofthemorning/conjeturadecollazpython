"""Control entero del argumento inverso en VENTANA_FAMILIAS.md."""

import argparse
from collections import defaultdict
from math import comb

from cotejar_tres_unos import caminar


def tramo(n, s, M):
    """Leer hacia atrás desde el destino. B es el aditivo en denominador 2^j."""
    def extender(j, t, B, suma):
        if t > s or t+n-j < s or 3**t > 2**j:
            return
        if j == n:
            if suma <= M*2**n:
                yield B
            return
        yield from extender(j+1, t, 2*B, 2*suma+3**t)
        yield from extender(j+1, t+1, 2*B+3**t, 2*suma+3**(t+1))

    return list(extender(0, 0, 0, 0))


def directo(n, s, M):
    """A partir de enteros, reconstruir los pesos de sufijos de ida."""
    aceptados = []
    for x in range(2**n):
        y, peso = caminar(x, n)
        if peso != s:
            continue
        u, t, suma = x, s, 0
        for i in range(n):
            if 3**t > 2**(n-i):
                break
            suma += 3**t*2**i
            bit = u % 2
            t -= bit
            u = (3**bit*u+bit)//2
        else:
            if suma <= M*2**n:
                B = 2**n*y-3**s*x
                assert y % 3**s == B*pow(2, -n, 3**s) % 3**s
                aceptados.append(B)
    return aceptados


def cruces(h, K):
    """Residuos que admiten una primera ganancia superior a K."""
    def recorrer(i, t, B):
        if 3**t > K*2**i:
            assert 2*3**t <= 3*K*2**i
            yield t, B*pow(2, -i, 3**t) % 3**t
        elif i < h and 3**(t+h-i) > K*2**h:
            yield from recorrer(i+1, t, 2*B)
            yield from recorrer(i+1, t+1, 2*B+3**t)

    tabla = defaultdict(set)
    for t, z in recorrer(0, 0, 0):
        tabla[t].add(z)
    return tabla


def caro(y, h, K):
    """Contraste físico sin usar aditivos ni residuos, desde un solo destino."""
    def invertir(w, i, t):
        if 3**t > K*2**i:
            return True
        if i == h:
            return False
        return invertir(2*w, i+1, t) or (w % 3 == 2 and invertir((2*w-1)//3, i+1, t+1))

    return invertir(y, 0, 0)


def estudiar(h, K, M, limite):
    c = 0
    while 2*2**c < 9*K:
        c += 1
    n = h+c
    s = 0
    while 3**(s+1) < 2**n:
        s += 1
    assert 3**s <= 2**n < 3**(s+1)
    total = tramo(n, s, n)
    assert len(total)*n >= comb(n, s)
    pasos = tramo(n, s, M)
    assert len(set(pasos)) == len(pasos)
    if n <= limite:
        assert sorted(pasos) == sorted(directo(n, s, M))
    q = 3**s
    grupos = defaultdict(list)
    for B in pasos:
        y = B*pow(2, -n, q) % q
        grupos[y].append(B)
    tabla = cruces(h, K)
    assert all(t <= s for t in tabla)
    excluidos = {y for y in grupos if any(y % 3**t in zs for t, zs in tabla.items())}
    for i, (y, aditivos) in enumerate(sorted(grupos.items())):
        assert y % 3 != 0 and len(aditivos) <= M+1
        assert max(aditivos) <= q*M
        assert all((B-aditivos[0]) % q == 0 for B in aditivos)
        for B in aditivos:
            z = y+q*(n+1)
            m, residuo = divmod(2**n*z-B, q)
            assert not residuo and m > 0 and caminar(m, n) == (z, s)
        if n <= limite or i < 100 or y in excluidos:
            assert caro(y, h, K) == (y in excluidos)
    print(h, n, s, len(total), len(pasos), len(grupos), len(excluidos),
          len(grupos)-len(excluidos), max(map(len, grupos.values()), default=0))


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--plazo", type=int, required=True)
    argumentos.add_argument("--factor", type=int, required=True)
    argumentos.add_argument("--suma", type=int, required=True)
    argumentos.add_argument("--directo", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(vars(opciones).values()) < 1:
        raise ValueError("Usar aserciones y parámetros positivos")
    print(f"K={opciones.factor}, M={opciones.suma}, contraste hasta n={opciones.directo}")
    print("h n s bajo_barrera suma_acotada residuos excluidos libres multiplicidad_max")
    for h in range(1, opciones.plazo+1):
        estudiar(h, opciones.factor, opciones.suma, opciones.directo)


if __name__ == "__main__":
    ejecutar()
