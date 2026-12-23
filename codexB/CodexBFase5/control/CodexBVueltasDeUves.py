"""Codex B. Cierre de un tramo de la red funcional. Sólo enteros.

Sin argumentos reproduce los tres controles y un caso de cien vueltas.
Con viajero y longitud (aristas de F) estudia un único bloque.
--copias r construye una imitación de exactamente r vueltas.
"""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("CodexBRedFuncional.py")))
M, W, T, traza, proyecta, salida, ficha = (R[k] for k in
    ("M", "W", "T", "traza", "proyecta", "salida", "ficha"))
H = M*3**45
assert __debug__ and H == 2**16*3**47


def escala(w):
    _, k, _, p, _, _ = salida(w)
    return M*2**k*3**(45-p)


def uve(w):
    return salida(w)[-1] % H


def palabra(z, L):
    b = p = 0
    s = []
    for i in range(L):
        s.append(str(z % 2))
        if z % 2:
            b = 3*b+2**i
            p += 1
        z = T(z)
    return z, p, b, ''.join(s)


@lru_cache(200)
def bloque(w, d):
    v = w
    ramas = []
    s = [uve(w)]
    z = salida(w)[-1]
    L = P = 0
    for _ in range(d):
        r = v % M
        v,k,j,p,q,u = salida(v)
        _,f,_,g,_,Z = salida(v)
        assert 0 < f-j <= 45 and traza(u,f-j) == (Z,g-q)
        ramas.append((r,k,j,p,q,f-j,g-q))
        s.append(Z % H)
        L += f-j
        P += g-q
    fin,impares,B,bits = palabra(z,L)
    A, C = 2**L, 3**P
    assert fin == salida(v)[-1] and impares == P and A*fin == C*z+B
    D, E = escala(w), escala(v)
    t, x = divmod(w,D*A)
    u, y = divmod(v,E*C)
    assert t == u == z//(H*A) == fin//(H*C)
    return dict(w=w, v=v, d=d, ramas=tuple(ramas), s=tuple(s), z=z, fin=fin,
                L=L, P=P, B=B, bits=bits, A=A, C=C, D=D, E=E, t=t, x=x, y=y)


def verifica(b, t):
    c = bloque(b["x"]+b["D"]*b["A"]*t,b["d"])
    assert all(c[k] == b[k] for k in
               ("ramas","s","L","P","B","bits","D","E","x","y"))
    assert c["t"] == t and c["v"] == b["y"]+b["E"]*b["C"]*t
    return c


def vuelve(b):
    return b["s"][0] == b["s"][-1]


def prueba(b):
    assert vuelve(b)
    A,C,D = b["A"], b["C"], b["D"]
    salto = (b["fin"]-b["z"])//H
    assert b["v"]-b["w"] == D*salto and b["fin"]-b["z"] == H*salto
    term = None if salto == 0 else 1+((salto & -salto).bit_length()-1)//b["L"]
    gamma = (b["y"]-b["x"])//D
    assert b["y"]-b["x"] == D*gamma
    assert salto == gamma+(C-A)*b["t"]
    f = b["P"] > 0 and C < A and b["B"] % (A-C) == 0
    assert f == (b["P"] > 0 and C < A and salto % (A-C) == 0)
    r = (-gamma*pow(C-A,-1,A)) % A
    doble = verifica(b,r)
    assert bloque(doble["w"],2*b["d"])["x"] == doble["w"]
    assert f == (doble["w"] == doble["v"])
    if f:
        assert doble["z"] == b["B"]//(A-C)
    return salto, term, doble["w"], f


def imita(b, r):
    assert vuelve(b) and r >= 1
    gamma = (b["y"]-b["x"])//b["D"]
    m = 2**((r-1)*b["L"])
    t = ((m-gamma)*pow(b["C"]-b["A"],-1,2*m)) % (2*m)
    c = verifica(b,t)
    assert prueba(c)[1] == r
    return c


def rompe(b, r):
    """Observación directa de todas las etiquetas hasta la primera distinta."""
    w = b["w"]
    d = b["d"]
    for i in range((r+1)*d+1):
        if uve(w) != b["s"][i%d]:
            assert r*d < i <= (r+1)*d
            return i
        w = salida(w)[0]
    raise AssertionError("No se observó la ruptura prevista")


def llega(x, tope=100000):
    for n in range(tope+1):
        if x == 1:
            return n
        x = T(x)
    return None


def semilla(a, b, n):
    """Residuo positivo próximo a a/b en los dos primos, para ensayar."""
    g = H*2**n
    z = a*pow(b,-1,g) % g
    if ((b*z-a)//g) % 2 == 0:
        z += g
    i,(w,d,_) = proyecta(z)
    assert i == 0 and traza(w,d)[0] == z
    return w


def entrada_directa(z):
    """Contraste sin tabla a 16, sin usar proyección ni la lista de visitas."""
    capa = [(z,0)]
    for d in range(45):
        opciones = [(-p,x) for x,p in capa if x % M in W]
        if opciones:
            a,w = min(opciones)
            return w,d,-a
        # Se incluyen hasta las ramas de múltiplos de tres.
        capa = [(2*x,p) for x,p in capa] + [
            ((2*x-1)//3,p+1) for x,p in capa if x % 3 == 2]
    raise ValueError(z)


def audita(w, d):
    for _ in range(d):
        v,k,j,p,q,z = salida(w)
        a,t = traza(w,k-1)
        assert entrada_directa(a) == (w,k-1,t) and T(a) == z
        assert entrada_directa(z) == (v,j,q) and (w,k) != (v,j)
        assert t+a%2 == p
        w = v


def muestra(b, repeticiones):
    print("Viajero",ficha(b["w"]))
    print("padre corte cita peso propio, ajeno, pasos reales, impares reales")
    for fila in b["ramas"]:
        print(*fila)
    print("Etiquetas",*b["s"])
    print("L P B paridades",b["L"],b["P"],b["B"],b["bits"])
    print("Entrada",b["x"],"+",b["D"]*b["A"],"n")
    print("Salida ",b["y"],"+",b["E"]*b["C"],"n")
    print("Índice conservado",b["t"])
    for t in (0,1,19,2**61+7):
        verifica(b,t)
    if not vuelve(b):
        print("El último resto difiere del inicial")
        return
    salto,r,menor,f = prueba(b)
    print("Desplazamiento con signo",salto,"vueltas de este viajero",r if r else "ilimitadas")
    print("Saldo",b["A"]-b["C"],"menor de dos vueltas",menor,"ciclo positivo",f)
    for t in repeticiones:
        u = imita(b,t)
        k = rompe(u,t)
        print("Imitación",t,"primer desacuerdo",k,"viajero",u["w"])


def controles():
    print("H",H)
    for w,d,espera in ((159,1,True),(semilla(23,5,50),2,False),
                       (semilla(-211,179,61),3,False)):
        b = bloque(w,d)
        assert prueba(b)[3] == espera
        audita(w,d)
        audita(b["x"],d)
        muestra(b,[1,2,10])
        print("Comprobados el último ganador y el relevo por el árbol inverso literal")
    w = semilla(-211,179,601)
    b = bloque(w,3)
    assert (b["bits"],b["L"],b["P"]) == ("111101",6,5)
    assert tuple(u[0] for u in b["ramas"]) == (28699,36123,481051)
    salto,r,_,f = prueba(b)
    i = rompe(b,r)
    j = llega(w)
    assert (r,i,j,f) == (100,301,4287,False)
    audita(w,3)
    print("Caso de cien vueltas",ficha(w))
    print("Cifras",len(str(w)),"salto",salto,"primera diferencia",i,"primera llegada a 1",j)
    v = w
    for _ in range(100):
        c = bloque(v,3)
        assert c["ramas"] == b["ramas"] and c["s"] == b["s"]
        assert c["v"] > v and c["fin"] > c["z"]
        v = c["v"]
    print("Cien crecimientos en la misma fase confirmados tanto en F como en T")


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("viajero",type=int,nargs="?")
    a.add_argument("enlaces",type=int,nargs="?",default=1)
    a.add_argument("--copias",type=int)
    u = a.parse_args()
    if u.enlaces <= 0 or (u.copias is not None and u.copias <= 0):
        a.error("Las longitudes y las cantidades deben ser positivas")
    if u.viajero is None:
        if u.copias:
            a.error("Para construir copias indique el viajero y los enlaces")
        controles()
    elif u.viajero<=0 or u.viajero % M not in W:
        a.error("El origen debe pertenecer a uno de los 6800 padres")
    else:
        muestra(bloque(u.viajero,u.enlaces),[u.copias] if u.copias else [])


if __name__ == "__main__":
    main()

