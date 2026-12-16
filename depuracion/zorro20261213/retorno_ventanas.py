"""Acotar el origen anterior por el peso de su prefijo hasta el mínimo."""
import argparse
from collections import Counter
import json
from pathlib import Path

from contraste_huellas import ampliar, prefijo
from ventanas_huella import candidatos, semillas


def posibles(k, m, J):
    # La primera banda admite j en lugar de p. Se mide la ganancia de usar p.
    x, y = 9*k-7, 81*k-61
    for j in range(J+1):
        v = 1
        for p in range(j+1):
            if v > 1 << j:
                break
            bajo = max(m, (((3*m-j) << j)+3*v-1)//(3*v))
            alto = min(y, (m << j)//v)
            if bajo <= alto:
                for d, e, tope in ((9, 2, x), (81, 20, y)):
                    inicio = bajo+(e-bajo) % d
                    for a in range(inicio, min(alto, tope)+1, d):
                        yield j, p, d, (a-e)//d, a, 3*v*a >= (3*m-p) << j
            v *= 3


def visitar(k, H, raices):
    cuenta = Counter()
    origenes = []
    for m, J in raices.items():
        for j, p, lado, l, a, ajustada in posibles(k, m, J):
            cuenta["amplia"] += 1
            if not ajustada:
                continue
            cuenta["peso"] += 1
            z = a
            impares = 0
            for _ in range(j):
                if z < m:
                    break
                impares += z % 2
                z = (3*z+1)//2 if z % 2 else z//2
            if z == m and impares == p:
                origenes.append((j+H-J, m, H-J, lado, l, j, p))
    return cuenta, sorted(origenes)


def calcular(k, H):
    if k < 1 or H < 0:
        raise ValueError("Se requieren k positivo y plazo no negativo")
    p = ampliar(prefijo(9*k+2, H) | prefijo(81*k+20, H))
    s = semillas(p)
    cuenta = Counter(objetivo=len(p), semillas=len(s))
    raices = candidatos(k, H, s, cuenta)
    ensayos, origenes = visitar(k, H, raices)
    print("Retorno", k, H, dict(cuenta), dict(ensayos), len(origenes), flush=True)
    return raices, ensayos, origenes


def tabla(salida, contactos, cruce):
    filas, pruebas, serie = [], [], []
    for u, H in ((495, 163), (603, 167), (851, 184), (885, 164)):
        k = 604731407530069+(u << 128)
        raices, c, visitas = calcular(k, H)
        filas.extend(f"{u} {m} {H-J}\n" for m, J in sorted(raices.items()))
        pruebas.extend(" ".join(map(str, (u,)+v))+"\n" for v in visitas)
        fila = dict(serie="banda_retorno", fecha="2026-12-16", indice=u, plazo=H,
                    total=c["amplia"], formula=c["peso"], copa=len(visitas), ambas=len(visitas))
        serie.append(json.dumps(fila, separators=(",", ":"))+"\n")
    for ruta, datos in ((salida, filas), (contactos, pruebas), (cruce, serie)):
        ruta.write_text("".join(datos), encoding="ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    accion = parser.add_subparsers(dest="modo", required=True)
    caso = accion.add_parser("caso")
    caso.add_argument("indice", type=int)
    caso.add_argument("plazo", type=int)
    grupo = accion.add_parser("tabla")
    grupo.add_argument("salida", type=Path)
    grupo.add_argument("contactos", type=Path)
    grupo.add_argument("cruce", type=Path)
    args = parser.parse_args()
    if args.modo == "tabla":
        tabla(args.salida, args.contactos, args.cruce)
    else:
        _, _, visitas = calcular(args.indice, args.plazo)
        for visita in visitas:
            print(*visita)
