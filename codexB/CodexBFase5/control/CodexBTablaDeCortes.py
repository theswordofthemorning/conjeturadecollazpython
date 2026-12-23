"""Codex B. Corte de la red mixta. Genera dos tablas comprobables en Lean.

Sin opciones exige que la fuente Lean entregada coincida. --lean escribe
esa fuente en la salida estándar. Sólo usa aritmética entera.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import sys

M = 3**7
CLASES = (0, 1, 3, 6, 7)
PUERTAS = (3455, 1215, 2719, 1983, 1951)
ARCHIVO = Path(__file__).resolve().parents[1]/"cruces/CodexBTablaDeCortes.lean"


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def imagen(z, m):
    """Todos los restos z+m*l en siete tritos, m potencia de tres."""
    a = min(M, m)
    return set(range(z % a, M, a))


def mascara():
    """Amplía las cabeceras. Sólo exige la clase de partida y la
    desigualdad de pendientes en todos los prefijos hasta 16."""
    pares = set()

    def visita(z, m, j):
        # El valor actual recorre z+m*n, m=3^(2+peso).
        if j == 16:
            pares.update(imagen(z, m))
            return
        for v in (z, z+m):
            p = v % 2
            h = m*(1+2*p)
            if h <= 9 << (j+1):
                continue
            if not p:
                pares.update(imagen(v, m))
            visita(T(v), h, j+1)

    for z in CLASES:
        visita(z, 9, 0)
    return pares


def puerta(q):
    """Cobertura necesaria después de la fecha 16, incluida la 28."""
    v, m = q, 1
    pares = set()
    for j in range(1, 13):
        m *= 1+2*(v % 2)
        v = T(v)
        if j == 12 or v % 2 == 0:
            pares.update(imagen(v, m))
    return pares


def sucesores(r, pares):
    return (1094*(3*r+1) % M,) + ((1094*r % M,) if r in pares else ())


def potencial(pares):
    """Itera hacia arriba el redondeo de la desigualdad con suelo 1000.
    La validez sólo depende de la comprobación local al terminar."""
    ramas = [sucesores(i, pares) for i in range(M)]
    w = [1000]*M
    for k in range(3000):
        v = [max(1000, (25*(w[a[0]]+(w[a[1]] if len(a) == 2 else 0))+46)//47)
             for a in ramas]
        if v == w:
            assert min(w) == 1000 and max(w) == 7020
            assert all(25*sum(w[j] for j in a) <= 47*w[r] for r, a in enumerate(ramas))
            return w
        w = v
    raise AssertionError("Falló la construcción del certificado")


def empaca(l, bits):
    assert all(0 <= t < (1 << bits) for t in l)
    return sum(z << (bits*i) for i, z in enumerate(l))


def fuente(pares, w):
    sec = ['''/- Codex B · Siete tritos. Fuente generada por CodexBTablaDeCortes.py.
   El núcleo vuelve a comprobar las coberturas y las desigualdades. -/
import CodexBCorteDeLaRed

namespace CodexBTablaDeCortes
''']
    sec.append(f"def lista : ℕ := {empaca([int(i in pares) for i in range(M)], 1):#x}\n")
    sec.append("def bloque : ℕ → ℕ")
    for i in range(9):
        n = empaca(w[243*i:243*(i+1)], 13)
        sec.append(f"  | {i} => {n:#x}")
    sec.append('''  | _ => 0

def marca (r : ℕ) : Bool := decide ((lista >>> r)%2=1)
def valor (r : ℕ) : ℕ := (bloque (r/243) >>> (13*(r%243)))%8192

end CodexBTablaDeCortes
#print axioms CodexBTablaDeCortes.marca
#print axioms CodexBTablaDeCortes.valor''')
    return "\n".join(sec)+"\n"


def costo(n):
    return Fraction(7020, 1000)*Fraction(47, 50)**n


def cifras(f):
    return str(f.numerator*10**22//f.denominator).rjust(22, "0")


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--lean", action="store_true")
    opt = a.parse_args()
    if not __debug__:
        a.error("Se necesitan las verificaciones de Python")
    pares = mascara()
    assert len(pares) == 530
    for q in PUERTAS:
        assert puerta(q) <= pares
    w = potencial(pares)
    assert costo(373) < Fraction(1, 10**9)
    codigo = fuente(pares, w)
    if opt.lean:
        sys.stdout.write(codigo)
        return
    assert codigo == ARCHIVO.read_text()
    print("Coincide la tabla de Lean")
    print("Estados", M, "permiten par", len(pares), "exigen impar", M-len(pares))
    print("Sufijos adicionales cubiertos", len(PUERTAS), "longitud", 12)
    print("Potencial mínimo y máximo", min(w), max(w))
    print("Para cada resto, 25 por la suma de los sucesores no supera 47 por el valor")
    print("Cota a 373 bits, truncada a 22 decimales", "0,"+cifras(costo(373)))
    print("Menos de una parte por mil millones", costo(373) < Fraction(1, 10**9))


if __name__ == "__main__":
    main()
