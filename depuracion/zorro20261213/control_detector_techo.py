"""Primera marca desde la segunda fecha y techo mínimo por dos métodos."""
import argparse
from array import array
from collections import defaultdict

from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante


def trayectoria(x, plazo):
    y = x
    marcas = []
    mayor = x
    for j in range(plazo+1):
        mayor = max(mayor, y)
        if y == 1:
            return marcas, mayor
        if j >= 2 and y % 27 == 20:
            marcas.append((24*(y//27)+17, j))
        y = paso(y)
    raise ArithmeticError(("No se alcanzó 1 en el plazo de control", x, plazo))


def controlar(techos, plazo):
    hasta = max(techos)
    padre = array("I", [0, 1])
    fuentes = []
    altas = defaultdict(list)
    marcas = {}
    criticos = 0
    mejor = (1, 1, 1)
    testigo = None
    for x in range(1, hasta+1):
        lista, pico = trayectoria(x, plazo)
        marcas[x] = lista
        M = max([x]+[c for c, _ in lista])
        altas[M].append(x)
        criticos += M > x
        exigir(2*(pico+1) <= 9*(M+1), (x, M, pico))
        if (pico+1)*(mejor[1]+1) > (mejor[2]+1)*(M+1):
            mejor = x, M, pico
        if M > x and testigo is None:
            testigo = x, M, pico, lista
    for a in range(1, max(altas)+1):
        for x in altas.get(a, ()):
            if x < a:
                exigir(representante(padre, x) != 1, (x, a-1))
        if a > 1:
            padre.append(a)
            _, n = anadir(padre, a)
            if a <= hasta and n is not None:
                fuentes.append((a, 24*n+17))
        for x in altas.get(a, ()):
            exigir(representante(padre, x) == 1, (x, a))
        if a in techos:
            cerradas = {representante(padre, s): c for s, c in fuentes if c > a}
            exigir(1 not in cerradas, a)
            contadas = fecha = 0
            for x in range(1, a+1):
                evento = next(((c, j) for c, j in marcas[x] if c > a), (0, 0))
                m = representante(padre, x)
                exigir(evento[0] == cerradas.get(m, 0), (a, x, evento, m))
                contadas += evento[0] > 0
                fecha = max(fecha, evento[1])
            print("M", a, "con marca exterior", contadas, "primera más tardía", fecha)
    print("Hasta", hasta, "techos mínimos verificados", hasta,
          "superiores al origen", criticos, "máximo techo", max(altas))
    print("Primer ejemplo", testigo)
    print("Mayor razón (pico+1)/(techo+1), origen, techo, pico", mejor)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--plazo", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or args.plazo < 0:
        parser.error("Se requieren techos positivos y plazo no negativo")
    controlar(set(args.techos), args.plazo)


if __name__ == "__main__":
    main()
