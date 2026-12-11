"""Predecesoras estrictamente menores por palabras del mapa abreviado y clases ternarias."""

import argparse

from cotejar_brecha import paso


def construir(max_impares):
    modulo = 3**max_impares
    testigos = {}
    posibles = set()
    # Extender la palabra vacía: tras j pasos la imagen es (3^s a + B)/2^j.
    estados = [(0,0,'')]
    j = 0
    while 2**(j+1) < modulo:
        nuevos = []
        for s, b, palabra in estados:
            nuevos.append((s,b,palabra+'0'))
            if s < max_impares:
                nuevos.append((s+1,3*b+2**j,palabra+'1'))
        estados = nuevos
        j += 1
        for s, b, palabra in estados:
            potencia = 3**s
            if 2**j >= potencia:
                continue
            r = b*pow(2**j,-1,potencia) % potencia
            for clase in range(r,modulo,potencia):
                posibles.add(clase)
                menor = clase if clase >= 2 else clase + modulo
                if clase not in testigos and 2**j*menor > b:
                    testigos[clase] = (palabra,b,potencia)
    return modulo, testigos, posibles


def verificar(max_impares):
    modulo, testigos, posibles = construir(max_impares)
    # Segunda enumeración por inicios binarios y T literal. Cada resto aporta
    # la clase de su extremo, sin calcular el aditivo por la palabra.
    otro = set()
    j = 1
    while 2**j < modulo:
        for a in range(1,2**j+1):
            fin = a
            s = 0
            for _ in range(j):
                s += fin%2
                fin = paso(fin)
            potencia = 3**s
            if s > max_impares or potencia <= 2**j:
                continue
            # Desde a+n*2^j (n>=0) se llega a fin+n*3^s. La primera
            # preimagen es positiva pero puede requerir n>0 para ser menor.
            for r in range(fin%potencia,modulo,potencia):
                menor = r if r >= 2 else r+modulo
                otra = a+(menor-fin)//potencia*2**j
                if 0 < otra < menor:
                    otro.add(r)
        j += 1
    assert otro == set(testigos)
    # Para el censo publicado no queda ninguna fibra cubierta sólo a partir
    # de algún representante superior. Informar del borde para otros topes.
    print("clases parciales", len(posibles-set(testigos)))
    if max_impares == 9:
        assert posibles == set(testigos)
    for r, (palabra, b, potencia) in testigos.items():
        m = r if r >= 2 else r+modulo
        a, residuo = divmod((2**len(palabra))*m-b,potencia)
        assert residuo == 0 and 0 < a < m
        x = a
        for bit in palabra:
            assert x%2 == int(bit)
            x = paso(x)
        assert x == m
    print("impares",max_impares,"modulo",modulo,"clases eliminadas",len(testigos))
    if modulo >= 9:
        print("por resto 0..8 mod 9",*[sum(r%9 == c for r in testigos) for c in range(9)])
    if modulo >= 81:
        print("certificado de 10 mod 81",testigos[10])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--impares",required=True,type=int)
    args = p.parse_args()
    if args.impares < 1:
        p.error("Se requiere al menos un impar.")
    verificar(args.impares)
