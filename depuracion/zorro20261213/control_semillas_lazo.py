"""Comprobar el certificado de pesos, las clases de consulta y sus cotas."""
import ast
from fractions import Fraction
from pathlib import Path

from control_vecinas_lazo import paso


BASE = Path(__file__).resolve().parent


def verificar():
    filas = (BASE / 'SemillasLazo.lean').read_text().splitlines()
    pesos = ast.literal_eval(next(f.split('#')[1] for f in filas if f.startswith("def pesos ")))
    factores = ast.literal_eval(next(f.split(':=')[1].strip() for f in filas if f.startswith("def factores ")))
    assert len(factores) == 18 and len(pesos) == 243
    for k, d in enumerate(factores, 1):
        assert d**4*8**k <= 27*10**24 < (d+1)**4*8**k
    margenes = []
    for x in range(1, 1458, 2):
        if not x % 3:
            continue
        precio = pesos[x % 243]
        assert 0 < precio <= 100000
        suma = ramas = 0
        for k, d in enumerate(factores, 1):
            u, resto = divmod(x*2**k-1, 3)
            if resto or not u % 3:
                continue
            assert u > 0 and u % 2 and 3*u+1 == x*2**k
            suma += pesos[u % 243]*d
            ramas += 1
        assert ramas == 6 and suma >= precio*10**6
        margenes.append(suma-precio*10**6)
    print("residuos, pesos extremos, menor margen", len(margenes),
          min(w for w in pesos if w), max(pesos), min(margenes))
    consultas, restos = [], []
    for fila in (BASE / 'puente_lazos_20261217.txt').read_text().splitlines():
        x, y, ruta = fila.split()
        a, b = int(x), int(y)
        assert 0 < b <= a and 96 % a == 0
        restos.extend(range(b, 97, a))
        u, v = Fraction(b), Fraction(b+a)
        for i in ruta:
            p, q = paso(u, i), paso(v, i)
            assert 0 < p < q and p.denominator == q.denominator == 1
            if int(i) >= 6:
                t, s = min(u, p), min(v, q)
                assert t % 24 == s % 24 == 19
                consultas.extend((t/b, (s-t)/a))
            u, v = p, q
        assert u == 2*b and v == 2*(b+a)
    assert sorted(restos) == list(range(11, 97, 12))
    assert min(consultas) >= 3 and max(consultas) <= 1157
    print("consultas, razones, factor", len(consultas)//2, min(consultas),
          max(consultas), 1157*18874368)
    assert 2**33*3 >= 1157*18874368


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Activar las comprobaciones de Python")
    verificar()
