"""Codex B. Límite de la unión de cilindros por centro con cola infinita."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path


def coste(r):
    j, s = int(r["j"]), int(r["s0"])
    a = [int(r["a"+str(i)]) for i in range(8)]
    assert int(r["b"]) == 14 and s == 26 and all(m>=0 for m in a)
    assert 389 <= j <= 393 and 3**int(r["w"])>2**j
    g = F(2**26,3**16)
    n = 8
    t = sum(v/(g*2**i)**2 for i,v in enumerate(a))
    h = g*2**n
    d = j+26+n
    cola = (d+8)/(5*h)+4/(3*h*h)
    # Segunda forma, en denominador 15 por 2^68.
    L = 3**16
    M = 2**34
    z = F(15*L**2*sum(v*4**(8-i) for i,v in enumerate(a))+3*(d+8)*L*M+20*L**2,15*M*M)
    assert t+cola == z < 1
    return z


def comprobar(op):
    for p in (op.columnas,op.centros):
        print(p.name, sha256(p.read_bytes()).hexdigest())
    assert op.centros.read_bytes() == op.contraste.read_bytes()
    print("Coinciden 8 fechas por fila")
    grupos = {"minimos": {}, "muestra": {}}
    por_nivel = Counter()
    with op.columnas.open() as a, op.centros.open() as b:
        for r,c in zip(DictReader(a),DictReader(b),strict=True):
            assert all(r[k]==c[k] for k in ("tipo","id","nodo"))
            tipo, p, k = r["tipo"], int(r["id"]), int(r["b"])
            assert p not in grupos[tipo] and 0<=k<=14
            grupos[tipo][p] = coste(c)
            for i in range(k+1):
                por_nivel[tipo,i]+=1
    assert [len(v) for v in grupos.values()] == [6142,1876]
    with op.perfil.open() as f:
        for r in DictReader(f):
            assert por_nivel["minimos",int(r["nivel"])] == int(r["abiertas"])
    for tipo,costos in grupos.items():
        peor = max(costos,key=costos.get)
        c = costos[peor]
        print(tipo,"total",len(costos),"a 14 tritos",por_nivel[tipo,14])
        print("Coste máximo",peor,c,"<",(10**9*c.numerator//c.denominator+1),"/10^9")
        print("Masa libre uniforme en la columna elegida >", (10**9*(1-c))//1, "/10^9")
        print("Niveles de 0 a 14",*(por_nivel[tipo,k] for k in range(15)))
    assert max(grupos["minimos"].values())<F(924,1000)
    assert max(grupos["muestra"].values())<F(814,1000)
    assert sum(por_nivel["minimos",k] for k in range(15))>0
    print("Casillas de mínimos contando los 15 niveles",sum(por_nivel["minimos",k] for k in range(15)))


if __name__ == "__main__":
    p=ArgumentParser(description=__doc__)
    for nom in ("columnas","centros","contraste","perfil"):
        p.add_argument("--"+nom,type=Path,required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    comprobar(p.parse_args())
