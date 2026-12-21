"""Primer contraste de la fase 4. Reloj T, con fecha cero y continuación tras 1."""
from argparse import ArgumentParser


def paso(x, multiplicador=3, signo=1):
    return (multiplicador*x+signo)//2 if x%2 else x//2


def prefijo(x, pasos):
    sitios = [x]
    for _ in range(pasos):
        sitios.append(paso(sitios[-1]))
    return sitios


def comparar(sitio, fantasma):
    duracion = 0
    while sitio%2 == fantasma%2:
        sitio = paso(sitio)
        fantasma = paso(fantasma)
        duracion += 1
    return duracion, sitio, fantasma


def escena(r, t):
    n = r+589824*t
    print("r", r, "t", t)
    for origen, inicio, fantasma in [(n, 3, -5), (n-1, 7, -1)]:
        lista = prefijo(origen, 16)
        duracion, valor, sombra = comparar(lista[inicio], fantasma)
        assert valor == prefijo(origen, inicio+duracion)[-1]
        print("origen", origen, "inicio", inicio, "fase", fantasma, "longitud", duracion,
              "salida", inicio+duracion, "valor", valor, "fase al salir", sombra)
        print("sitios", *lista)
        print("paridades", "".join(str(x%2) for x in lista))
        print("cociente de entrada", (lista[inicio]-fantasma)//2**duracion)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--resto", type=int, required=True)
    p.add_argument("--indices", type=int, nargs="+", required=True)
    op = p.parse_args()
    if op.resto < 2 or min(op.indices) < 0:
        p.error("Usar un resto mayor que 1 y parámetros naturales")
    for t in op.indices:
        escena(op.resto, t)
