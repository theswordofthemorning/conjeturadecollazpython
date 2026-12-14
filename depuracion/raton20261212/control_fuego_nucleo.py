"""Contraste con T en enteros con signo, órbitas positivas y levantamiento modular."""
import argparse


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def trayectoria(x, pasos):
    valores = [x]
    for _ in range(pasos):
        valores.append(paso(valores[-1]))
    return valores


def ciclos():
    lista = [-1]
    for inicio, largo in ((-5, 3), (-17, 11)):
        camino = trayectoria(inicio, largo)
        assert camino[-1] == inicio
        lista.extend(camino[:-1])
    assert len(set(lista)) == 15 and max(map(abs, lista)) < 256
    assert set(map(paso, lista)) == set(lista)
    camino = trayectoria(-729, 38)
    assert camino.index(-1) == 38 and sum(x % 2 for x in camino[:-1]) == 18
    for x in lista[1:]:
        y = trayectoria(x, 88)[-1]
        z = trayectoria(729*x, 88)[-1]
        print("origen", x, "paso 88", y, z)
        assert y in lista and z in lista and y != z
    return lista


def levantar(p, w):
    # Buscar directamente 2^i w ≡ 1+3^p (mod 3^(p+1)), desde i=1 o 2.
    objetivo = 1+3**p
    i = 1 if w % 3 == 2 else 2
    periodo = 2
    modulo = 3
    for _ in range(p):
        modulo *= 3
        i, = (j for j in (i, i+periodo, i+2*periodo)
              if (pow(2, j, modulo)*w-objetivo) % modulo == 0)
        periodo *= 3
    # La paridad de 2^i w selecciona n ≡ 1 (mod 6).
    assert (pow(2, i, 2*modulo)*w-objetivo) % (2*modulo) == 0
    return i


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    for nombre in ("alturas", "copias", "potencias"):
        lector.add_argument("--"+nombre, nargs="+", type=int, required=True)
    p = lector.parse_args()
    if not __debug__ or min(p.alturas+p.copias+p.potencias) < 1:
        lector.error("Dar enteros positivos y activar aserciones")
    lista = ciclos()
    print("alturas", *p.alturas, "copias", *p.copias)
    casos = 0
    for a in p.alturas:
        if a >= 38:
            assert trayectoria(729*(2**a-1), 38)[-1] == trayectoria(2**(a-14)-1, 24)[-1]
        for u in p.copias:
            for h in lista:
                x = 2**a*u+h
                if x <= 0:
                    continue
                margen = 38 if h == -1 else 96
                if a >= margen:
                    izq = trayectoria(x, a-margen)
                    der = trayectoria(729*x, a-margen)
                    assert set(izq).isdisjoint(der)
                    casos += 1
                if h == -1 and a >= 38:
                    assert trayectoria(729*x, a)[-1] == 3**(a-14)*u-1
                    assert trayectoria(x, a)[-1] == 3**a*u-1
    print("pares de prefijos disjuntos", casos)
    for altura in p.potencias:
        testigos = [levantar(altura, 2**a-1) for a in p.alturas if a % 2]
        print("p", altura, "exponentes de 2 para M impares", *testigos)


if __name__ == "__main__":
    main()
