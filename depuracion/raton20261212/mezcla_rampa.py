"""Comprueba el inventario por inversión directa, sin la función altura."""

import argparse


def recorrer(x, pasos):
    impares = 0
    for _ in range(pasos):
        if x % 2:
            x = (3*x+1)//2
            impares += 1
        else:
            x //= 2
    return x, impares


def invertir(blanco, mayor, limite):
    # Si faltan a lo sumo u impares hacia atrás, todo origen x satisface
    # 3^u (x+1) >= 2^u (valor+1). La rama par se corta por crecimiento.
    pila = [(blanco, 0, 0)]
    visitas = set()
    while pila:
        valor, pasos, impares = pila.pop()
        u = limite-impares
        if (valor+1)*2**u >= (mayor+1)*3**u:
            continue
        if valor < mayor:
            visitas.add((valor, pasos, impares))
        pila.append((2*valor, pasos+1, impares))
        if u and valor % 3 == 2:
            pila.append(((2*valor-1)//3, pasos+1, impares+1))
    return visitas


def verificar(t, e, n, exhaustivo):
    mayor = 2**t*n-1
    blanco, resto = divmod(3**t*n-1, 2**e)
    assert not resto and recorrer(mayor, t+e) == (blanco, t)
    previstos = set()
    if e >= 2:
        previstos = {((mayor-1)//2, t+e-1, t),
                     (3*(mayor+1)//4-1, t+e-2, t-1),
                     (mayor-1, t+e, t)}
    for a, j, s in previstos:
        assert 0 < a < mayor and recorrer(a, j) == (blanco, s)
    if exhaustivo:
        visitas = invertir(blanco, mayor, t)
        assert visitas == previstos, (t, e, n, visitas ^ previstos)
    return len(previstos)


def comprobar(limite, repeticiones):
    assert limite >= 6 and repeticiones >= 1
    casos = visitas = 0
    for t in range(limite+1):
        for e in range(t//3+1):
            modulo = 2**e
            base = pow(3, -t, modulo) or 1
            for indice in range(repeticiones):
                n = base + modulo*indice
                if t == 0 and n == 1:
                    continue
                visitas += verificar(t, e, n, True)
                casos += 1
    print(f"Inversión completa hasta t={limite}, e de 0 a piso(t/3), {repeticiones} n por clase.")
    print(f"{casos} casos positivos, {visitas} visitas (origen, reloj, impares).")
    assert verificar(3000, 1000, pow(3, -3000, 2**1000), False) == 3
    print("También se verificaron las tres llegadas para t=3000, e=1000.")
    filas = []
    for r in range(1, 97):
        p, s = recorrer(r, 5)
        q = 3**(s+1)
        assert 1 <= p <= q
        if p == q-1:
            filas.append(r)
    print("Filas con p=q−1:", *filas)
    assert filas == [64, 80, 84, 85, 88, 90, 92, 93, 94, 95]


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("limite_t", type=int)
    opciones.add_argument("repeticiones", type=int)
    args = opciones.parse_args()
    comprobar(args.limite_t, args.repeticiones)
