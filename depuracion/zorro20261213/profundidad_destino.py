"""Distancia al primer visitante elegido menor dentro del destino inicial."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from subprocess import run

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso
from control_revision_ruta import origen
from control_transicion import enteros
from reloj_terminales import recorrido


def preguntas(datos, carpeta, h):
    """Sólo interesan contactos para los que se acreditó el destino menor."""
    L = 2 << h
    w = {s: a for s, a, *_ in enteros(datos/f"base{h}")}
    consulta = {t: m for t, _, m, *_ in enteros(carpeta/f"visita{h}")}
    claves = {}
    for s, v, d, t, r, _ in enteros(carpeta/f"contactos{h}"):
        if w[s] < L or w[s] % 2 == 0 or not r or not 0 <= w[r] < w[s]:
            continue
        par = w[s], t
        claves[par] = min(claves.get(par, (6, 0)), (d, v))
    return claves, consulta


def consultar(carpeta, ejecutable, h, nuevos, listas, por_hoja):
    if not nuevos:
        return
    ruta = carpeta/f"pedidos{h}"
    ruta.write_text("".join(f"{t}\n" for t in sorted(nuevos)))
    lados = carpeta/f"envios{h}"
    with (carpeta/f"lecturas{h}").open("w") as salida:
        run([ejecutable, str(h), ruta, lados], stdout=salida, check=True)
    for t in nuevos:
        por_hoja[t] = []
    H = 6*h//5
    for (v,) in enteros(lados):
        if v not in listas:
            secuencia = recorrido(origen(v), H)[0]
            exigir(len(secuencia) == len(set(secuencia)), (h, v))
            listas[v] = secuencia
        tocan = nuevos.intersection(listas[v])
        exigir(tocan, (h, v))
        for t in tocan:
            por_hoja[t].append(v)
    for t, b, m, *_ in enteros(carpeta/f"lecturas{h}"):
        exigir(t in nuevos and b == min(por_hoja[t]), (h, t, b))
        exigir(m == min(filter(elegido, por_hoja[t]), default=-1), (h, t, m))


def visitar(t, w, por_hoja):
    if marca(t) < w:
        return marca(t)
    return next((v for v in por_hoja[t] if v < w and elegido(v)), None)


def avanzar(capa, vistos, por_hoja, listas):
    # Cada par (t, signo) conserva un camino. Signo 1 para avanzar y 2 para retroceder.
    nueva = {}
    for (t, signo), camino in capa.items():
        for v in por_hoja[t]:
            lista = listas[v]
            indice = lista.index(t)
            for j, u in enumerate(lista):
                if u in vistos:
                    continue
                exigir(not (signo & 2 and j > indice), (t, u, v, camino))
                estado = u, signo | (1 if j > indice else 2)
                nueva.setdefault(estado, camino+(v, u))
    exigir(nueva, (capa, vistos))
    vistos.update(t for t, _ in nueva)
    return nueva


def revisar(camino, w, H):
    exigir(elegido(camino[-1]) and camino[-1] < w, (w, camino))
    for i in range(1, len(camino), 2):
        x = origen(camino[i])
        faltan = set(camino[i-1:i+2:2])
        for _ in range(H+1):
            faltan.difference_update(hojas(x))
            if not faltan:
                break
            x = paso(x)
        exigir(not faltan, (w, camino, i))


def resolver(datos, carpeta, ejecutable, h, salida):
    claves, consulta = preguntas(datos, carpeta, h)
    pendientes, soluciones = {}, {}
    for w, t in sorted(claves):
        m = consulta[t]
        if 0 <= m < w:
            soluciones[w, t] = 1, (t, m)
        else:
            exigir(marca(t) >= w, (w, t))
            pendientes[w, t] = ({(t, 0): (t,)}, {t})
    listas, por_hoja = {}, {}
    while pendientes:
        nuevos = {t for (w, _), (capa, _) in pendientes.items() for t, _ in capa
                  if marca(t) >= w and t not in por_hoja}
        consultar(carpeta, ejecutable, h, nuevos, listas, por_hoja)
        for clave, (capa, vistos) in list(pendientes.items()):
            w = clave[0]
            exitos = {}
            for (t, signo), camino in capa.items():
                v = visitar(t, w, por_hoja)
                if v is not None:
                    exitos.setdefault(signo, camino+(v,))
            if exitos:
                soluciones[clave] = sum(1<<i for i in exitos), exitos[min(exitos)]
                del pendientes[clave]
            else:
                pendientes[clave] = avanzar(capa, vistos, por_hoja, listas), vistos
    cuenta = Counter()
    for w, t in sorted(claves):
        d, v = claves[w, t]
        mascara, camino = soluciones[w, t]
        revisar(camino, w, 6*h//5)
        j = len(camino)//2-1
        exigir(camino[0] == t and len(camino) == 2*j+2, camino)
        print(h, w, d, v, j, mascara, *camino, file=salida)
        cuenta[j] += 1
    print(h, len(claves), len(por_hoja), len(listas), sorted(cuenta.items()), flush=True)


def principal():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--datos", type=Path, required=True)
    opciones.add_argument("--salida", type=Path, required=True)
    opciones.add_argument("--ejecutable", type=Path, required=True)
    opciones.add_argument("--alturas", type=int, nargs="+", choices=range(13, 22), required=True)
    args = opciones.parse_args()
    print("h pares consultas lados distancias")
    with (args.salida/"caminos.txt").open("w") as salida:
        for h in sorted(set(args.alturas)):
            resolver(args.datos, args.salida, args.ejecutable.resolve(), h, salida)


if __name__ == "__main__":
    principal()
