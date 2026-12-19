"""Contraste en pesos, sin los enteros empaquetados del verificador Lean.

Se cuentan periodos enteros de t. En el signo que aún no pueda decidirse se
admite el valor 1. Para el primer tramo se cotejan las palabras físicas y
los dos signos terminales recorriéndolos en sentido contrario.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def paso(z):
    return z//2 if z%2 == 0 else (3*z+1)//2


def leer(archivo):
    grupos = Counter()
    ejemplos = {}
    for fila in archivo.read_text().splitlines():
        r = x = int(fila.split()[0])
        w = 0
        for _ in range(16):
            w += x%2
            x = paso(x)
        assert w >= 11 and x%3
        grupos[w,x%3] += 1
        ejemplos.setdefault((w,x%3), (r,x))
    assert sum(grupos.values()) == 6800
    return grupos, ejemplos


def precio(h):
    k = 0
    lista = []
    for j in range(h+1):
        while 3**k <= 2**j:
            k += 1
        assert k == 4961*j//7863 + 1
        lista.append(k)
    return lista


def comprobar(ejemplos, n, corte, cuenta):
    # Inversión de la condición del lateral desde los últimos bits
    # conocidos. No se usa el autómata con memoria de los plazos largos.
    total = Counter()
    for (w, resto), (r, x) in ejemplos.items():
        for t in range(2**n):
            y = x + 9*3**w*t
            z = r + 589824*t
            for _ in range(16):
                z = paso(z)
            assert z == y
            lista = []
            u = w
            for j in range(16,16+n):
                lista.append((j,y,u))
                u += y%2
                y = paso(y)
            if u < corte[16+n]:
                continue
            s = 1
            for j,z,q in reversed(lista):
                if z%3 == 1:
                    s = z%2
                if q+s-1 < corte[j]:
                    break
            else:
                total[w,resto] += 1
    for a in ejemplos:
        assert total[a] == cuenta[a], (a, total[a], cuenta[a])


def aumentar(fila, j, corte, ajustar):
    sig = Counter()
    for (w,a,pide), cantidad in fila.items():
        assert a in (1,2) and w>=corte[j]
        solicitado = ajustar and (pide or w==corte[j])
        arrastra = a==2 and solicitado
        sig[w+1,2,arrastra] += cantidad
        if w>=corte[j+1] and not (a==1 and solicitado):
            sig[w,3-a,arrastra] += cantidad
    return sig


def medir(padres, umbrales, cotejo):
    grupos, ejemplos = leer(padres)
    h = max(umbrales)-3
    assert 0 <= cotejo <= min(16,h-16) and 16 <= h <= 8192
    corte = precio(h)
    grueso = [94*j//149+1 for j in range(h+1)]
    estados = Counter({(w,a,False):k for (w,a),k in grupos.items()})
    anteriores = estados
    recta = estados
    pruebas = {g: Counter({(*g, False):1}) for g in grupos}
    print("R,n,j,inicial,recta,con_signo,bits,pendiente_0,pendiente_1")
    for j in range(16,h+1):
        n = j-16
        if n <= cotejo:
            cantidades = {g: sum(fila.values()) for g,fila in pruebas.items()}
            comprobar(ejemplos,n,corte,cantidades)
            assert sum(grupos[g]*v for g,v in cantidades.items()) == sum(estados.values())
        if j+3 in umbrales:
            a = 1+sum(anteriores.values())
            b = 1+sum(recta.values())
            c = 1+sum(estados.values())
            p = sum(v for (w,_,e),v in estados.items() if not e and w>corte[j])
            assert 1<=c<=b<=a<=1+6800*2**n
            print(j+3,n,j,a,b,c,c.bit_length(),p,c-1,sep=",")
        if j==h:
            break
        if n < cotejo:
            pruebas = {g:aumentar(f,j,corte,True) for g,f in pruebas.items()}
        estados = aumentar(estados,j,corte,True)
        recta = aumentar(recta,j,corte,False)
        anteriores = aumentar(anteriores,j,grueso,False)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--umbrales", type=int, nargs="+", required=True)
    p.add_argument("--cotejo", type=int, required=True)
    medir(**vars(p.parse_args()))
