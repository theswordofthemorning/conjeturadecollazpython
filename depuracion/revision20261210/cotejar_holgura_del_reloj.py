"""Certifica todos los M con primer fallo a distancia acotada de M log₂3, a cualquier H."""
import argparse

from cotejar_coste_racional import paso_escalado
from cotejar_reloj_del_primer_trit_libre import fechas, opciones


def destinos(r, q, holgura):
    cortes = {}
    for d in range(1, (1 << holgura)+1):
        z, v = d, 0
        for j in range(holgura+1):
            if z == 1:
                b = (r+q)*3**v-q*d
                assert b not in cortes
                cortes[b] = j, v
                break
            v += int(z % 2 == 0)
            z = (3*z-1)//2 if z % 2 else z//2
    return cortes


def comprobar(r, q, U, plazo, memoria, contraste):
    cortes = destinos(r, q, U)
    tope = (r+q) << U
    marcas = bytearray(min(memoria, tope+1))
    perfil = {K: {} for K in (64, 2, 1)}

    def llega(x):
        vistos = set()
        while True:
            if x < len(marcas) and marcas[x]:
                marca = marcas[x]
                break
            if x in cortes:
                marca = 2
                break
            if x in vistos:
                marca = 1
                break
            if len(vistos) >= plazo:
                raise ValueError(f'Órbita escalada pendiente en {x}.')
            vistos.add(x)
            x = paso_escalado(x, q)
        for y in vistos:
            if y < len(marcas):
                marcas[y] = marca
        return marca == 2

    def cargar(t, s, j, v, tipo):
        M = s-v
        if M < 2 or 1 << (t+j) > (1 << U)*3**M:
            return
        e = t-M
        for K in perfil:
            h = t+j+min(map(len, opciones(M, e, tipo, K)))
            if (1 << h) <= (1 << U)*3**M:
                perfil[K][M] = min(h, perfil[K].get(M, h))

    aciertos = 0
    for a in range(1, tope, 2):
        if not llega(a):
            continue
        aciertos += 1
        siguiente = paso_escalado(a, q)
        if siguiente % 2 == 0:
            tipo = 'OE'
        else:
            tipo = 'OOO' if paso_escalado(siguiente, q) % 2 else 'OOE'
        vistos = {}
        t = s = 0
        x = a
        while x not in vistos:
            if x < len(marcas) and marcas[x] == 1:
                break
            if t > plazo:
                raise ValueError(f'Falta cerrar la fuente {a}.')
            vistos[x] = t, s
            if x in cortes:
                cargar(t, s, *cortes[x], tipo)
            s += x % 2
            x = paso_escalado(x, q)
            t += 1
        if x in vistos:
            entrada, peso = vistos[x]
            longitud, impares = t-entrada, s-peso
            assert 2**longitud > 3**impares
            for b, (t0, s0) in vistos.items():
                if t0 < entrada or b not in cortes:
                    continue
                j, v = cortes[b]
                t1, s1 = t0+longitud, s0+impares
                while (1 << (t1+j))*3**v <= (1 << U)*3**s1:
                    cargar(t1, s1, j, v, tipo)
                    t1 += longitud
                    s1 += impares

    for M in range(2, contraste+1):
        directo = fechas(r, q, M, max(U, 2))
        for K, cita in directo.items():
            esperado = cita.h if (1 << cita.h) <= (1 << U)*3**M else None
            assert perfil[K].get(M) == esperado
    print(f'U={U}, {len(cortes)} cortes, {tope//2} fuentes impares, {aciertos} alcanzan algún corte.')
    for K, datos in perfil.items():
        print(f'Objetivo {K}: todos los pares (M,h) con esta holgura: {sorted(datos.items())}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--holguras', nargs='+', type=int, required=True)
    ap.add_argument('--memoria', type=int, required=True)
    ap.add_argument('--pasos', type=int, required=True)
    ap.add_argument('--contraste', type=int, required=True)
    args = ap.parse_args()
    if min(args.holguras) < 0 or args.memoria < 0 or min(args.pasos, args.contraste) < 1:
        ap.error('Los presupuestos de memoria y holgura deben ser no negativos y los plazos positivos.')
    for U in args.holguras:
        comprobar(737902, 6385, U, args.pasos, args.memoria, args.contraste)
