"""Codex B · R209–218. Constructor de ascensos y un último puente a voluntad.

Ejemplos
  python3 -IB CodexBImitaValles.py --clases 23 23 23 --k 0
  python3 -IB CodexBImitaValles.py --padre 327679 --clases 32 68 23 --k 2
  python3 -IB CodexBImitaValles.py --clases 50 32 --destino 7
La opción --destino recibe la coordenada de un valle o 0.
Se imprime un certificado entero, que conserva una potencia de 2 sin
desplegarla. --expande E permite desplegar la potencia si el exponente es ≤ E. Sin argumentos se hacen los controles.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import runpy

V = runpy.run_path(str(Path(__file__).with_name("CodexBValles.py")))
(M, T, W, valor, toma, sigue, normal, sube, alto, valle, puente, coteja, ruta,
 VALLES, CUATRO, ABIERTOS) = (V[k] for k in
    ("M", "T", "W", "valor", "toma", "sigue", "normal", "sube", "alto",
     "valle", "puente", "coteja", "ruta", "VALLES", "CUATRO", "ABIERTOS"))
assert __debug__


def traza(x, n):
    p = 0
    for _ in range(n):
        p += x % 2
        x = T(x)
    return x, p


def entrada(w, b, d=0, h=0):
    """R216–218. w ya incluye el desplazamiento de la subfamilia."""
    assert b in CUATRO
    J = 16+d
    y, p = traza(w, J)
    L = 3**(2+h+p)
    a = (1024*((b+1) % 8)+31-y)*pow(L, -1, 8192) % 8192
    x = w + (M << d)*3**h*a
    f = y+L*a
    assert f % 1024 == 31
    i = (f-31)//1024
    s = 729*i+23
    H = p+h+6
    assert valle(s) and s % 72 == b
    for t in range(2):
        z = x + (M << (d+13))*3**h*t
        v = s+72*3**H*t
        assert traza(z, J+8) == (valor(v), p+6)
        assert puente(normal(toma(traza(z, J)[0])))[:3] == (27*(32*(i+8*L*t)+1), v, v)
    return a, s, H


def fechas(w, a):
    z = w + M*a
    salidas = []
    for j in range(16):
        if z % 4 == 3 and alto((z+1)//4):
            salidas.append(j)
        z = T(z)
    assert z % 32 == 31
    return tuple(salidas)


def ajusta(u, a, h):
    """Elección por tritos de R209. Contraste final mediante pow modular."""
    assert u > 0 and u % 3 and a % 3 and h > 0
    m = 3**h
    i = int(u % 3 != a % 3)
    y, resto, paso, salto = (u << i) % m, 3, 2, 4 % m
    for _ in range(1, h):
        resto *= 3
        for j in range(3):
            if (y-a) % resto == 0:
                break
            i += paso
            y = y*salto % m
        else:
            raise ArithmeticError("Falla el ajuste por tritos")
        paso *= 3
        salto = pow(salto, 3, m)
    assert 0 <= i < paso and pow(2, i, m)*u % m == a % m
    return i, paso


def ultimo(a, H, v):
    """En la progresión r=a+72·3^H·j, selecciona un puente hasta v.
    El resultado (i,A,B,D) codifica j=(A·2^i+B)/D."""
    assert valle(a) and (v == 0 or valle(v))
    u = 1 if not v else valor(sigue(v))
    assert u % 3 and normal(toma(u)) == v
    # r=alfa*t+beta, 3^c*t+eta = 2^i*u+1
    alfa, beta, c, eta = {2: (2, 0, 4, 0), 6: (2, 0, 3, 0), 4: (4, 0, 4, 0),
                           0: (8, 0, 5, 0), 7: (8, 7, 4, 72)}[a % 8]
    objetivo = 3**c*(a//alfa) + eta-1
    i, ciclo = ajusta(u, objetivo, H+2+c)
    l = max(3, (3**c*(a+1)+eta).bit_length())
    if i < l:
        i += ((l-i+ciclo-1)//ciclo)*ciclo
    D = 3**c*72*3**H
    A = alfa*u
    B = alfa*(1-eta)+(beta-a)*3**c
    assert (A*pow(2, i, D)+B) % D == 0 and i >= l
    return i, A, B, D


def enlace(a, H, b, K):
    """R212–214. Imagen y cambios de índice entre dos progresiones.
    El índice de partida se recupera como j = c + F·j'."""
    assert a % 72 in ABIERTOS and b in CUATRO and K >= 0
    # r=alfa*i+beta. Tras las primeras subidas queda z=3^c*i+d.
    alfa,beta,c,d = {0:(8,0,3,0), 2:(16,10,3,17), 4:(32,28,4,71), 7:(8,7,2,8)}[a % 8]
    L = 3**(H+2)
    m = K+1
    J = 256*4**m
    # Resto para que el alto p de la construcción entregue s≡b mod 72.
    fin = 27+32*((3*(b+1)) % 8)
    i2 = (4**m*(fin*pow(9**m, -1, 256) % 256)-d)*pow(3**c, -1, J) % J
    i3 = ((a-beta)//8)*pow(alfa//8, -1, L) % L
    i = i2 + J*((i3-i2)*pow(J, -1, L) % L)
    if alfa*i+beta < a:
        i += J*L*((a-(alfa*i+beta)+alfa*J*L-1)//(alfa*J*L))
    def evalua(j):
        r = alfa*j+beta
        z = 3**c*j+d
        assert z % 4**m == 0
        p = 9**m*(z//4**m)
        assert p % 32 == 27 and p % 3 == 0
        s = (27*p+7)//32
        assert 32*s == 27*p+7 and s % 72 == b and 2**K*r < s
        assert (r-a) % (8*L) == 0 and r >= a
        assert puente(r)[:3] == (p, s, s)
        return (r-a)//(8*L), s
    j, s = evalua(i)
    f, R = alfa//8*J, H+c+2*m+3
    assert evalua(i+J*L) == (j+f, s+72*3**R)
    return j, f, s, R


def construye(clases, K, v, w=None, d=0, h=0):
    assert clases and all(b in CUATRO for b in clases)
    if w is None:
        a, H = clases[0], 0
        base, factor = a, 72
        bits = None
    else:
        bits, a, H = entrada(w, clases[0], d, h)
        base, factor = w+(M << d)*3**h*bits, (M << (d+13))*3**h
    for b in clases[1:]:
        c, F, a, H = enlace(a, H, b, K)
        base, factor = base+factor*c, factor*F
    i,A,B,D = ultimo(a, H, v)
    return base, factor, a, H, i,A,B,D,bits


def controla(clases, K, v=0, w=None, expande=2000000, detalle=False):
    base, F, a, H, i,A,B,D,bits = construye(clases, K, v, w)
    def comprueba(j):
        x = base+F*j
        if w is None:
            z = x
        else:
            assert (x-w) % M == 0 and ((x-w)//M) % 8192 == bits
            y = traza(x, 24)[0]
            z = toma(y)
            assert y == valor(z)
        r = z
        for b in clases[1:]:
            p, t, q, _ = puente(r)
            assert q == t and q % 72 == b and q > 2**K*r
            r = q
        assert r == a+72*3**H*j and z % 72 == clases[0]
        return x, r
    x, r = comprueba(0)
    comprueba(1)
    if detalle:
        print("Entrada", "índice" if w is None else "entero del padre "+str(w), "=", base, "+", F, "·j")
        print("j = (", A, "· 2^(", i, ") + (", B, ")) /", D)
    if i <= expande:
        j = ((A << i)+B)//D
        assert j >= 0 and j*D == (A << i)+B
        x,r = comprueba(j)
        p, t, q, _ = puente(r)
        assert q == v
        if x.bit_length() < 256:
            z = valor(x) if w is None else x
            if v == 0:
                coteja(toma(z))
        if detalle:
            print("Comprobación desplegada en la red, primer valor en bits", x.bit_length())
        estado = "desplegado"
    else:
        estado = "simbólico"
    return i, H, estado


def repaso():
    print("R209–218 | Los testigos simbólicos mantienen la potencia de dos sin desplegar.")
    print("Destinos individuales desde las 25 clases con 0 y 1 trito adicional")
    for H in range(2):
        cuantos = 0
        for a in VALLES:
            for h in range(3**H):
                z = a+72*h
                for v in (0, *VALLES):
                    i,A,B,D = ultimo(z,H,v)
                    r = z+72*3**H*(((A << i)+B)//D)
                    assert normal(r) == r and r % (72*3**H) == z
                    assert puente(r)[2] == v
                    cuantos += 1
        print("H", H, "puentes comprobados", cuantos)
    print("Subidas impuestas y un puente más al destino")
    for w,cs,K,v in ((None,[23],0,0),(None,[23,23],0,0),(None,[23]*20,2,0),
                     (327679,[32,68,23,50],3,0),(27,[50,32],5,7)):
        i,H,tipo = controla(cs,K,v,w)
        print(w or "valle",cs,"factor mayor que",2**K,"destino",v,
              "H final",H,"exponente",i,tipo)
    print("Raíz → cada padre → 13 bits y 0 tritos. Fecha 24 de T.")
    fech, letras = Counter(), Counter()
    modelo = runpy.run_path(str(Path(__file__).with_name('CodexBPatrones.py')))['MODELO']
    cruce = Counter()
    calendario = {}
    for r in sorted(W):
        assert normal((r+1)//4) == (r+1)//4 and (r+1)//4 % 72 in ABIERTOS
        anteriores = set()
        for b in CUATRO:
            a,s,H = entrada(r,b)
            f = fechas(r,a)
            anteriores.add(f)
            letras[b] += 1
            if r == 327679:
                print("Padre",r,"clase",b,"índice",a,"+8192t","valle",s,"+72·3^",H,"·t")
        assert len(anteriores) == 1
        f = anteriores.pop()
        fech[f] += 1
        cruce[modelo[r],f] += 1
        calendario[r] = f
    print("Entradas",sorted(letras.items()),"fechas distintas de puentes previos", len(fech))
    print("Por número de puentes antes de la fecha 16",
          [(d,sum(n for f,n in fech.items() if len(f)==d)) for d in sorted(set(map(len,fech)))])
    print("Fecha de origen de cada puente y cantidad de padres", sorted(fech.items()))
    print("Plantillas R53, calendarios, pares ocupados",len(set(modelo.values())),len(fech),len(cruce))
    assert len(fech)==39 and len(cruce)==447 and len(set(modelo.values()))==39
    print("Padre, plantilla R53 y calendario", [(r,modelo[r],calendario[r]) for r in (27,495,1951)])
    assert modelo[27]==modelo[495]!=modelo[1951] and calendario[495]!=calendario[27]==calendario[1951]
    print("Muestra numérica en el padre 327679. Se fija j=0 para la progresión de salida.")
    print("El último puente queda libre en esta muestra.")
    cs,K = [23,23,23,23,23], 1
    x,_,_,_,_,_,_,_,_ = construye(cs,K,0,327679)
    z = traza(x,24)[0]
    camino = coteja(toma(z))
    assert z == valor(camino[0][0])
    print("viajero",x,"índice",(x-327679)//M,"T^24",z)
    print("valle de inicio, cima, llegada sin cancelar, destino, subidas")
    for i,f in enumerate(camino[:len(cs)-1]):
        assert f[0] % 72 == f[3] % 72 == 23 and f[3]>4*f[0]
        print(*f)
    y, pasos = x, 0
    while y != 1 and pasos < 100000:
        y = T(y)
        pasos += 1
    assert y == 1
    print("Total de puentes desde T^24",len(camino),"primer 1 desde el viajero, fecha T", pasos)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--clases", type=int, choices=CUATRO, nargs="+")
    p.add_argument("--k", type=int, default=0)
    p.add_argument("--padre", type=int)
    p.add_argument("--destino", type=int, default=0)
    p.add_argument("--expande", type=int, default=2000000)
    o = p.parse_args()
    if o.clases is None:
        repaso()
    elif o.k<0 or o.expande<0 or o.destino<0 or (o.destino and not valle(o.destino)) or (
            o.padre is not None and o.padre not in W):
        p.error("Revisa el exponente, el valle de destino y el padre.")
    else:
        print("Exponente, precisión final y formato", controla(o.clases,o.k,o.destino,o.padre,o.expande,True))
