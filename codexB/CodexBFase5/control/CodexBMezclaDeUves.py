"""Codex B. R170 a R174. Unión de dos dibujos de V por paridades elegidas.

Sin argumentos contrasta dos cierres opuestos y un falso escape en
la red funcional. Las posiciones se cuentan en pasos de T y en F.
Los ensayos de llegada a uno tienen un tope local de 100000 pasos.
"""
from pathlib import Path
import runpy

S = runpy.run_path(str(Path(__file__).with_name("CodexBVueltasDeUves.py")))
(M, H, T, traza, salida, bloque, escala, uve, imita, rompe, llega, audita) = (
    S[k] for k in ("M", "H", "T", "traza", "salida", "bloque", "escala",
                   "uve", "imita", "rompe", "llega", "audita"))
assert __debug__


def tras_cuatro(z):
    """La posición del impar se elige entre los cuatro pasos."""
    for i in range(4):
        w, t = divmod(16*z-2**i, 3)
        if t == 0 and w % 3:
            assert traza(w, 4) == (z, 1)
            return w
    raise AssertionError(z)


def antes(v):
    k = salida(v)[1]
    a = traza(v, k-1)[0]
    e = a % 2
    y = a
    for _ in range(47-e):
        y = tras_cuatro(y)
    y *= 2**(4*e)
    assert traza(y, 188) == (a, 47-e)
    assert traza(y, 189) == (salida(v)[-1], 47)
    return y


def origen(bits):
    """Inversión de una palabra binaria, módulo 2 elevado a su longitud."""
    assert set(bits) <= {'0', '1'}
    z, k = 0, 1
    for b in reversed(bits):
        k *= 2
        z = 2*z if b == '0' else (2*z-1)*pow(3, -1, k) % k
    assert S['palabra'](z, len(bits))[3] == bits
    return z


def fijas(x, paso, a, k):
    """Primer n con x+paso*n en a+2^k N."""
    modulo = 2**k
    n = ((a-x)*pow(paso, -1, modulo)) % modulo
    if x+paso*n < a:
        n += modulo*((a-x-paso*n-1)//(paso*modulo)+1)
    assert x+paso*n >= a and (x+paso*n-a) % modulo == 0
    return n


def recorre(x, L):
    w, d, t = x, 0, 0
    while t < L:
        w, _, j, _, _, _ = salida(w)
        delta = salida(w)[1]-j
        assert delta >= 1
        t += delta
        d += 1
    assert t == L
    return d, w


def une(w, m, v, n, bits):
    """El dibujo de w durante m enlaces y el de v durante n."""
    c, f = bloque(w, m), bloque(v, n)
    L, R, k = c["L"], f["L"], len(bits)
    u, t = traza(c["fin"], 16)
    a, y = origen(bits), antes(v)
    l, g = traza(a, k)
    h = fijas(l, 3**g, y, 205+R)
    i = fijas(u, 3**(c["P"]+47+t), a+2**k*h, k+205+R)
    x = w+c["D"]*2**L*i
    d, f0 = recorre(x, L+16+k+189)
    assert d > m and (f0-v) % (escala(v)*2**R) == 0 and f0 >= v
    b = bloque(x, d+n)
    assert b["s"][:m+1] == c["s"] and b["s"][d:] == f["s"]
    assert b["L"] == L+205+k+R and b["P"] == c["P"]+t+g+47+f["P"]
    assert b["bits"][L+16:L+16+k] == bits
    assert b["bits"][:L] == c["bits"] and b["bits"][L+205+k:] == f["bits"]
    return b, d


def cierra(w, m, b, r):
    L = bloque(w, m)["L"]
    k = 2*(L+205+r+1)
    c, d = une(w, m, w, 0, str(b)*k)
    assert c["s"][0] == c["s"][d]
    assert c["L"] == 3*(L+205)+2*(r+1)
    assert c["t"] >= 0
    a = bloque(c["x"], d)
    for z in (c, a):
        if b:
            assert z["z"]*2**r < z["fin"]
        else:
            assert z["fin"]*2**r < z["z"]
    return c


def informe(c, veces):
    k, r = salida(c["w"])[1:4:2]
    b = imita(c, veces)
    x, d = b["w"], b["d"]
    i, j = rompe(b, veces), llega(x)
    print("Enlaces", d, "tiempo", b["L"], "impares", b["P"], "pares", b["L"]-b["P"])
    print("Padre", x % M, "bits del dibujo", k+b["L"], "tritos", 45-r)
    print("Imitación de", veces, "vueltas. Origen en hexadecimal", hex(x))
    print("Primera diferencia en F", i, "primera llegada a 1 en T", j)
    assert j is not None and j >= k+veces*b["L"]
    return b


def dos_signos(w, m, r, veces):
    u = bloque(w, m)
    print("Prefijo desde", w, "enlaces", m, "tiempo", u["L"], "impares", u["P"])
    print("Etiquetas", *u["s"])
    print("Exponente mínimo exigido por vuelta", r)
    for bit in (0, 1):
        print("Subida" if bit else "Bajada")
        c = cierra(w, m, bit, r)
        b = informe(c, veces)
        assert b["s"][:m+1] == u["s"]
        x = b["w"]
        for _ in range(veces):
            f = bloque(x, c["d"])
            assert c["s"] == f["s"] and c["bits"] == f["bits"]
            if bit:
                assert f["z"]*2**r < f["fin"]
            else:
                assert f["fin"]*2**r < f["z"]
            x = f["v"]
        audita(b["w"], m)


def dos_salidas(w, b, veces):
    a = bloque(w, b)
    y = w+a["D"]*2**a["L"]
    m = b+1
    u, v = bloque(w, m)["s"], bloque(y, m)["s"]
    assert u[:-1] == v[:-1] and u[-1] != v[-1]
    c, d = une(w, m, y, m, "")
    assert m < d <= bloque(w, m)["L"]+205
    # La última posición de v se pega al inicio de un puente de regreso.
    f, h = une(c["w"], c["d"], w, 0, "101001011")
    assert f["s"][0] == f["s"][-1]
    print("Grupo", *u[:-1])
    print("Salidas", u[-1], v[-1], "separación", d, "repetición cada", h, "enlaces")
    z = informe(f, veces)
    x, posiciones = z["w"], []
    for i in range(veces*h):
        if i % h == 0:
            assert bloque(x, m)["s"] == u
            posiciones.append(i)
        if i % h == d:
            assert bloque(x, m)["s"] == v
            posiciones.append(i)
        x = salida(x)[0]
    print("Comienzos de las dos lecturas en F", *posiciones)
    assert len(posiciones) == 2*veces


if __name__ == "__main__":
    dos_signos(327679, 6, 20, 3)
    dos_salidas(327679, 5, 6)
