"""Codex B · R282–290. Control de las palabras en cuatro cifras.

Un recorrido por T registra todos los sitios tras la entrada común T².
Otro usa las ocho filas. Sólo se toma t=0 en cada padre. En la prueba
general de Lean la cota 37w es suficiente para todos los orígenes.
"""
from itertools import combinations
from pathlib import Path
import runpy

A = runpy.run_path(str(Path(__file__).with_name("CodexBCincoLetras.py")))
T, U, W, lee, orden, FILAS, sitio = (
    A[k] for k in ("T", "U", "W", "lee", "orden", "FILAS", "sitio"))
assert __debug__ and 3**306 <= 2**485


def via_fila(x):
    filas = [(y+9*3**p*((x-g)//(9 << l)), l, p, a)
             for a, _, g, l, p, y in FILAS if (x-g) % (9 << l) == 0]
    fila, = filas
    return fila


def mide_racha(x):
    d, resto = divmod(29*x-2*(x % 9), 9)
    assert resto == 0 and 0 < d < 4*x
    v = (d & -d).bit_length()-1
    n = 0
    while (5*(n+1)+(x % 9 == 2))//2 <= v:
        n += 1
    y = x
    for _ in range(n):
        assert orden(lee(y)) == 3
        y = U(y)[0]
    assert orden(lee(y)) != 3
    return n


def ruta(r):
    t, p, z = 2, 2, T(T(r))
    assert z == (9*r+5)//4 and lee(z) == "D"
    camino = []
    while t <= 1000:
        if sitio(z):
            camino.append((z, t, p))
            if z == 2:
                assert T(z) == 1 and U(z)[0] == z
                return camino
        p += z % 2
        t += 1
        z = T(z)
    raise AssertionError("Corte del control")


def palabra(x, n):
    s = []
    for _ in range(n):
        y, _, _, a = via_fila(x)
        s.append(str(orden(a)))
        x = y
    return "".join(s)


def minimo(sucesor, donde):
    # El entero guarda la primera cifra en los dos bits inferiores.
    # Al pasar de k a k+1 se abre una cifra por la izquierda.
    dic = {x: 0 for x in sucesor}
    ultimo_par = None
    for k in range(1, 101):
        dic = {x: orden(lee(x))+4*dic[y] for x, y in sucesor.items()}
        if k in (1, 4, 8, 16) or len(set(dic.values())) == len(dic):
            print("Ancho", k, "códigos distintos", len(set(dic.values())))
        inversa = {}
        for x, a in dic.items():
            if a in inversa:
                ultimo_par = inversa[a], x
                break
            inversa[a] = x
        else:
            x, y = ultimo_par
            assert palabra(x, k-1) == palabra(y, k-1)
            assert palabra(x, k) != palabra(y, k)
            print("Ancho mínimo para todas las posiciones", k)
            for z in (x, y):
                print("  sitio", z, "padre e índice U", *donde[z], "lectura", palabra(z, k))
            return k
    raise AssertionError("Ampliar el corte de palabras")


def encuentro(x, y, ramas, k):
    a, b = ramas[x], ramas[y]
    # Contraste independiente con palabras de las filas.
    cajas = {palabra(t[0], k): j for j, t in enumerate(b)}
    i, j = next((i, cajas[z]) for i, t in enumerate(a) if (z := palabra(t[0], k)) in cajas)
    assert (i, j) == next((u, v) for u, f in enumerate(a) for v, g in enumerate(b)
                          if f[0] == g[0])
    assert a[i][0] == b[j][0]
    print(x, y, "primera V común", a[i][0], "posiciones U", i, j,
          "fechas T", a[i][1], b[j][1], "pesos", a[i][2], b[j][2])


def principal():
    ramas = {r: ruta(r) for r in sorted(W)}
    donde, sucesor = {}, {2: 2}
    for r, v in ramas.items():
        for i, (x, t, p) in enumerate(v):
            donde.setdefault(x, (r, i))
            if i < len(v)-1:
                y, u, q = v[i+1]
                assert via_fila(x) == (y, u-t, q-p, lee(x))
                assert sucesor.setdefault(x, y) == y
        # Todos los anchos posteriores al último limpio ven 2 dos veces.
        n = len(v)-1
        s = bytes(orden(lee(x)) for x, _, _ in v) + bytes(n+2)
        assert len({s[i:i+n] for i in range(n+1)}) == n+1
        assert s[n:n+n+1] == s[n+1:n+n+2]
    print("Raíz → 6800 padres, sólo t=0. Entrada en T²")
    print("Posiciones hasta el primer 2 incluido", sum(map(len, ramas.values())))
    print("Sitios diferentes", len(sucesor), "máximo", max(sucesor))
    print("Mayor plazo U hasta 2 y base", *max((len(v)-1, r) for r, v in ramas.items()))
    print("Mayor racha de treses y sitio", *max((mide_racha(x), x) for x in sucesor))
    n = minimo(sucesor, donde)
    w = max(v[0][0] for v in ramas.values()).bit_length()
    print("Bits para los sitios iniciales", w, "cota suficiente 37w", 37*w)
    print("Cota suficiente al usar el tamaño del viajero", 37*(max(W).bit_length()+2))
    for r, s in combinations((566299, 65535, 378351), 2):
        encuentro(r, s, ramas, n)
    for k in range(37, 10001):
        t = k//37 + (485*k+305)//306 - k - 3
        assert 0 <= t <= k and 5+(485*t+305)//306 <= 5*(k-t)//2
    print("Desigualdad del corte comprobada en k=37..10000, w=floor(k/37)")


if __name__ == "__main__":
    principal()

