"""Recuperar sólo las nuevas incidencias desde el paquete de mínimos."""
import argparse
from pathlib import Path

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso
from control_revision_ruta import origen
from control_transicion import enteros, pares
from reloj_terminales import recorrido


def extraer(datos, carpeta, h):
    L, H = 2 << h, 6*h//5
    base = {s: (w, tam, n) for s, w, _, tam, n, *_ in enteros(datos/f"base{h}")}
    grupos = list(enteros(datos/f"grupos{h}"))
    antiguo = {}
    for v, s, x in grupos:
        for t in recorrido(origen(v), H)[0]:
            exigir(antiguo.setdefault(t, s) == s, (v, s, t))
    exigir(len(antiguo) == sum(n for s, (_, _, n) in base.items() if s != 1), h)
    nuevas = pares(datos/f"p{h}")
    libres = (set(nuevas) | set(nuevas.values())) - base.keys()
    exigir(not libres.intersection(antiguo), h)
    # Los vértices antiguos se contrajeron a su sumidero. Cada terminal
    # nuevo es extremo de al menos una flecha nueva en el cociente.
    consultas = set()
    marcas = set()
    contactos = []
    visitas = []
    for v, s, x in grupos:
        fechas = {}
        for d in range(1, 6):
            for t in hojas(x):
                r = antiguo.get(t, 0 if t in libres else 1)
                if r != s:
                    fechas.setdefault(t, (d, r))
            if v % 2 and elegido(v) and x % 72 == 17:
                w = 2*(x//72)+1
                if L <= w < 2*L and v < w and elegido(w):
                    visitas.append((w, v, d))
            x = paso(x)
        for t, (d, r) in fechas.items():
            contactos.append((s, v, d, t, r, marca(t)))
            consultas.add(t)
            if r == 0:
                marcas.add(t)
    exigir(marcas == libres, (h, len(marcas), len(libres)))
    ruta = Path(__file__).with_name("ventana_exacta_20261216.txt")
    tabla = ruta.read_text().splitlines()
    anterior = dict(zip(tabla[0].split(), map(int, tabla[h-12].split()), strict=True))
    exigir((h, len(grupos), len(set(v for _, v, *_ in contactos)), len(contactos)) ==
           tuple(anterior[c] for c in ("h", "lados", "salen", "contactos")), h)
    for nombre, filas in (("contactos", contactos), ("visitas", visitas),
                          ("consultas", [(t,) for t in consultas])):
        with (carpeta/f"{nombre}{h}").open("w") as archivo:
            for fila in sorted(filas):
                print(*fila, file=archivo)
    print(h, len(grupos), len(contactos), len(consultas), len(libres), flush=True)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--datos", type=Path, required=True)
    opciones.add_argument("--salida", type=Path, required=True)
    opciones.add_argument("--alturas", nargs="+", type=int, choices=range(13, 22), required=True)
    args = opciones.parse_args()
    args.salida.mkdir(parents=True, exist_ok=True)
    print("h lados contactos hojas nuevas")
    for h in sorted(set(args.alturas)):
        extraer(args.datos, args.salida, h)
