"""Primeras marcas por plazo. Comparación directa e inversa y cotas de cruce."""
import argparse

from control_regreso_total import exigir, paso


def exterior(z, M):
    return z % 27 == 20 and 8*z > 9*M+7


def adelante(X, M, h, A):
    primeras = {}
    for x in range(1, X+1):
        y = x
        for j in range(1, h+1):
            y = paso(y)
            if j >= 2 and exterior(y, M):
                if y <= A*M:
                    primeras[y] = min(j, primeras.get(y, h+1))
                break
    return primeras


def atras(X, M, h, A):
    inferiores = [0]*(h+1)
    superiores = [0]*(h+1)
    primeras = {}
    for z in range(20, A*M+1, 27):
        if not exterior(z, M):
            continue
        pendientes = [(z, 0, 1)]
        necesarios = suficientes = h+1
        while pendientes:
            y, j, potencia = pendientes.pop()
            if j > 0 and exterior(y, M):
                continue
            if y <= X:
                exigir(j >= 2, (X, M, z, y, j))
                primeras[z] = min(j, primeras.get(z, h+1))
            if potencia*X > z << j:
                exigir(y <= X and j >= 2, (X, M, z, y, j))
                exigir(2*(1 << (h-j))*27*potencia <= 81*z, (X, z, j, potencia))
                suficientes = min(suficientes, j)
                necesarios = min(necesarios, j)
                continue
            if j >= 2 and j < necesarios:
                for n in range(j, necesarios):
                    if potencia*(X+(1 << n)) > z << j:
                        necesarios = n
                        break
            if j < h and potencia*pow(3, h-j)*(X+(1 << h)) > z << h:
                pendientes.append((2*y, j+1, potencia))
                if y % 3 == 2:
                    pendientes.append(((2*y-1)//3, j+1, 3*potencia))
        exigir(necesarios <= primeras.get(z, h+1) <= suficientes,
               (X, M, h, z, necesarios, primeras.get(z), suficientes))
        for n in range(necesarios, h+1):
            superiores[n] += 1
        for n in range(suficientes, h+1):
            inferiores[n] += 1
    return primeras, inferiores, superiores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--origenes", nargs="+", type=int, required=True)
    parser.add_argument("--factores", nargs="+", type=int, required=True)
    parser.add_argument("--banda", type=int, required=True)
    args = parser.parse_args()
    if min(args.origenes) < 1 or min(args.factores) < 2 or args.banda < 2:
        parser.error("Se requiere X≥1 y factores y banda de al menos dos")
    for X in args.origenes:
        h = X.bit_length()-1
        for K in args.factores:
            M = K*X
            directas = adelante(X, M, h, args.banda)
            inversas, inf, sup = atras(X, M, h, args.banda)
            exigir(directas == inversas, (X, M, set(directas) ^ set(inversas)))
            cuentas = [sum(j <= n for j in directas.values()) for n in range(h+1)]
            for n in range(h+1):
                exigir(inf[n] <= cuentas[n] <= sup[n], (X, M, n))
            print("X", X, "M", M, "banda hasta", args.banda*M, "fechas 0 a", h,
                  "cuentas", *cuentas, "cotas finales", inf[h], sup[h])


if __name__ == "__main__":
    main()
