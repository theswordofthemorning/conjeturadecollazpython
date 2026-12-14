"""Diferencias z admisibles en cada fila y masa de la unión con B divisiones."""
import argparse
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from rachas_filas import colas, entradas, referencias
from divisiones_filas import avanzar, fila


def longitud(m):
    pasos = pares = 0
    while m > 1:
        if m % 2:
            m = (3*m-1)//2
        else:
            m //= 2
            pares += 1
        pasos += 1
    return pasos, pares


def verificar_fila(r, b, m, d):
    p, q = fila(r)
    delta = 13+d-b
    for u in (19, 20, 53, 200):
        for v in (0, 1, 5):
            n = (p+1)*pow(2, -u, q) % q
            n += q*((n+1) % 2 + 2*v)
            k, resto = divmod(2**u*n-p-1, q)
            l, otro = divmod(3**d*2**(u-delta)*n-m-p, q)
            assert n % 2 and resto == otro == 0 and 0 <= l < k
            y, a = avanzar(r+96*k, 5+u)
            x, c = avanzar(r+96*l, 5+u-delta)
            assert y+1 == 3**13*(x+1) == 3**u*n
            assert sum(a[5:]) == u and c[5:].count(0) == b


def certificado(r, b, m, d):
    p, q = fila(r)
    h = 19-(13+d-b)
    k = -(p+1)*pow(q, -1, 2**19) % 2**19
    n = (p+q*k+1)//2**19
    l = (2**h*3**d*n-m-p)//q
    return (f"theorem fila{r} : Regla {r} := testigo {r} {p} {q} {k} {l} {n} {h} {m} {d} "
            "(by decide) (by decide) (by decide) (by decide)")


def escribir_lean(destino, reglas):
    lineas = ["import DiferenciaTrece", "open DiferenciaTrece", "", *reglas, "",
              "theorem filas (r : Nat) (hr : 1 ≤ r) (hs : r ≤ 96) : Regla r := by",
              "  match r with", "  | 0 => omega"]
    lineas.extend(f"  | {r} => exact fila{r}" for r in range(1, 97))
    lineas.extend(["  | n+97 => omega", "", "#print axioms filas"])
    destino.write_text("\n".join(lineas)+"\n", encoding="utf-8")


def clasificar(destino):
    reglas = []
    niveles = referencias(18)
    listas = {}
    print("r  z ausentes  |  z=13: b m d δ τ+δ  |  desde z₀: z₀ b m d")
    for r in range(1, 97):
        p, q = fila(r)
        # Cuando ambos lados son cero módulo q, el mismo m,d sirve para todo z≥z₀.
        d0 = next(d for d in range(7) if (p+1)*3**d % q == 0)
        b0, m0 = min((b, m) for b, nivel in enumerate(niveles)
                     for m in nivel if (p+m) % q == 0)
        z0 = max(1, b0+next(i for i in range(6) if 2**(i+d0) >= 3**d0))
        assert z0 <= 19
        ausentes = tuple(z for z in range(1, z0)
                         if not next(entradas(p, q, z, niveles), None))
        tiempo, b, m, d = min((longitud(m)[0]+13+d-b, b, m, d)
                               for b, m, d in entradas(p, q, 13, niveles))
        assert longitud(m)[1] == b and tiempo <= 19
        verificar_fila(r, b, m, d)
        reglas.append(certificado(r, b, m, d))
        listas[r] = ausentes
        print(f"{r:2} {','.join(map(str, ausentes)) or '∅':26} | "
              f"{b:2} {m:5} {d} {13+d-b:2} {tiempo:2} | {z0:2} {b0:2} {m0:5} {d0}")
    assert set().union(*listas.values()) == set(range(1, 13))
    assert listas[27] == tuple(range(1, 9))
    assert [r for r in listas if 12 in listas[r]] == [59]
    print("Listas de exclusiones distintas:", len(set(listas.values())))
    if destino is not None:
        escribir_lean(destino, reglas)
    return listas


def avanzar_estado(i, j, H, a):
    # 3^max(j−i,0)(Y+1)=3^max(i−j,0)(X+1)−H.
    # El bit a es común a todas las comparaciones del mayor.
    b = (a+H) % 2
    I, J = i+a-1, j+b-1
    c = min(max(j-i, 0)+b, max(i-j, 0)+a)
    R = 3**(a+b-c)*H-3**max(J-I, 0)*(1-a)+3**max(I-J, 0)*(1-b)
    assert R % 2 == 0
    return J, R//2


def mover(i, conjunto, a):
    I = i+a-1
    siguientes = set()
    for j, H in conjunto:
        J, R = avanzar_estado(i, j, H, a)
        if colas(I, J, R):
            siguientes.add((J, R))
    return I, tuple(sorted(siguientes))


@lru_cache(None)
def exito(i, conjunto):
    if not conjunto:
        return Fraction()
    if (i, 0) in conjunto:
        return Fraction(1)
    par = exito(*mover(i, conjunto, 0))
    siguiente = mover(i, conjunto, 1)
    # Si la rama impar vuelve al mismo conjunto, p=(par+p)/2.
    if siguiente == (i, conjunto):
        return par
    return (par+exito(*siguiente))/2


def masa(e, diferencias):
    return exito(*mover(e, tuple((e-z, 0) for z in diferencias), 0))


def comparar_estados(maximo):
    # Cotejo de la regla con la evolución de dos sitios enteros reales.
    for z in range(1, 14):
        for D in range(1, 96, 2):
            y, x = 3**z*D-1, D-1
            H, i, j = 0, maximo, maximo-z
            for _ in range(maximo):
                a, b = y % 2, x % 2
                if i+a < 1 or j+b < 1:
                    break
                J, R = avanzar_estado(i, j, H, a)
                y, x = avanzar(y, 1)[0], avanzar(x, 1)[0]
                i -= 1-a
                j -= 1-b
                assert j == J
                H = 3**max(i-j, 0)*(x+1)-3**max(j-i, 0)*(y+1)
                assert H == R


def comprobar(maximo, destino):
    assert 18 <= maximo <= 26
    listas = clasificar(destino)
    comparar_estados(maximo)
    print("Presupuesto B y densidad relativa de éxito en la fila 27, u≥3B")
    anterior = 0
    for B in range(18, maximo+1):
        admisibles = [z for z in range(1, B+1) if z not in listas[27]]
        p = masa(B, admisibles)
        assert anterior < p <= 1
        if B == 18:
            assert p == Fraction(1, 524288)
        print(B, p)
        anterior = p


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("maximo", type=int, choices=range(18, 27))
    opciones.add_argument("--lean", type=Path)
    args = opciones.parse_args()
    comprobar(args.maximo, args.lean)
