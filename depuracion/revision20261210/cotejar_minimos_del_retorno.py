"""Cuenta las fibras del reloj de uniones que reciben algún sitio hasta el límite."""
import argparse
from fractions import Fraction


def padres(y, incremento):
    for impar in (0, 1):
        sitio = (2*y-1)//3 if impar else 2*y
        paso = 2*incremento//3 if impar else 2*incremento
        if impar:
            assert incremento % 3 == 0
        while sitio % 9 not in (2, 8):
            sitio *= 2
            paso *= 2
        yield sitio, paso


def siguiente(y):
    impares = 0
    for pasos in range(1, 5):
        impares += y % 2
        y = y//2 if y % 2 == 0 else (3*y+1)//2
        if y % 9 in (2, 8):
            return y, pasos, impares
    raise AssertionError("Se superó la cota de vuelta.")


def longitud_union(intervalos):
    ultimo = -1
    total = 0
    for inicio, fin in sorted(intervalos):
        primero = max(inicio, ultimo + 1)
        if primero <= fin:
            total += fin - primero + 1
            ultimo = fin
    return total


def cotejar(h, limite, desde=0):
    modulo = 3**(h+2)
    cuenta = 0
    masa = Fraction(0)
    masa_etiquetada = Fraction(0)
    cuenta_etiquetada = 0
    for r in range(2, modulo, 3):
        if r % 9 == 5:
            continue
        nivel = [(r, modulo)]
        for _ in range(h):
            nivel = [padre for sitio, paso in nivel for padre in padres(sitio, paso)]
        masa += Fraction(1, min(paso for _, paso in nivel))
        por_paso = {}
        intervalos = []
        for sitio, paso in nivel:
            grupo = por_paso.setdefault(paso, [])
            inicio = max(0, (desde-sitio)//paso + 1)
            fin = (desde+limite-sitio)//paso
            if inicio <= fin:
                intervalos.append((inicio, fin))
                grupo.append((inicio, fin))
        cuenta += longitud_union(intervalos)
        cuenta_etiquetada += sum(longitud_union(grupo) for grupo in por_paso.values())
        masa_etiquetada += sum(Fraction(1, paso) for paso in por_paso)
    imagen = set()
    etiquetas = set()
    for x in range(desde+1 + (1-desde)%3, desde+limite+1, 3):
        if x % 9 != 5:
            reloj = peso = 0
            for _ in range(h):
                x, pasos, impares = siguiente(x)
                reloj += pasos
                peso += impares
            imagen.add(x)
            etiquetas.add((x, reloj, peso))
    assert len(imagen) == cuenta
    assert len(etiquetas) == cuenta_etiquetada
    return masa * Fraction(9, 2), cuenta, masa_etiquetada * Fraction(9, 2), cuenta_etiquetada


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--relojes", type=int, nargs="+", required=True)
    parser.add_argument("--limite", type=int, required=True)
    parser.add_argument("--desde", type=int, default=0)
    args = parser.parse_args()
    if min(args.relojes) < 1 or args.limite < 2 or args.desde < 0:
        parser.error("Se requieren relojes positivos y límite≥2.")
    for reloj in args.relojes:
        print(reloj, *cotejar(reloj, args.limite, args.desde))
