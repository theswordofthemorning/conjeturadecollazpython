"""Primera hoja con código distinguido menor, desde el mismo origen."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido, votar
from control_fibra_total import codigo, indice
from control_regreso_total import exigir, hojas, paso
from reloj_terminales import extremo, F


def marca(s):
    return codigo(s//3 if s % 3 == 0 else s//6)


def primero(v, plazo):
    x = 9*indice(v)+2
    s, i = extremo(x, True)
    exigir(elegido(v) and marca(s) == v, (v, s))
    # Ninguna flecha real consume menos de una unidad.
    y, pares = x, 0
    for _ in range(plazo):
        pares += y % 2 == 0
        y = paso(y)
    tope = pares+extremo(y, False)[1]
    saltos = 0
    while marca(s) >= v and i < tope:
        s, a = extremo(F(s)//2, True)
        i += 1+a
        saltos += 1
    exigir(marca(s) < v and i <= tope, ("plazo insuficiente", v, plazo))
    a, e, fisico, anterior = x, 0, None, -1
    for H in range(plazo+1):
        J = e+extremo(a, False)[1]
        exigir(anterior <= J, (x, H))
        menores = [t for t in hojas(a) if marca(t) < v]
        exigir(bool(menores) == (J >= i), (v, H, i, J, menores))
        if a < x and fisico is None:
            fisico = H
        if menores:
            u = marca(s)
            exigir(s in menores and elegido(u) and s in hojas(9*indice(u)+2), (x, s, u))
            return dict(v=v, x=x, H=H, hora=i, saltos=saltos, anterior=anterior,
                        limite=J, valor=a, hoja=s, menor=u, fisico=fisico)
        anterior = J
        e += a % 2 == 0
        a = paso(a)
    raise ArithmeticError((v, plazo))


def medir(datos, h, plazo):
    H = 6*h//5
    casos, pendientes = [], []
    votos = defaultdict(Counter)
    with (datos/f"{h}.lados").open() as f:
        for linea in f:
            v, w, _, _, _, _, ambos, _, _ = map(int, linea.split())
            if v != w:
                continue
            r = primero(v, plazo)
            exigir(r["H"] > H, r)
            casos.append(r)
            votar(votos, "codigo_doble", ambos < w, r["H"] <= 2*H)
            if ambos == w:
                pendientes.append(r)
                votar(votos, "codigo_triple", r["fisico"] is not None and r["fisico"] < r["H"],
                      r["H"] <= 3*H)
                votar(votos, "codigo_largo", r["H"] <= 5*H, r["H"] <= 10*H)
                votar(votos, "codigo_antes", r["fisico"] is None, r["fisico"] == r["H"])

    def resumen(grupo):
        d = Counter(r["H"] for r in grupo)
        return dict(total=len(grupo), maximo=max(grupo, key=lambda r: r["H"]),
                    saltos=max(r["saltos"] for r in grupo),
                    horas=max(r["hora"] for r in grupo), plazos=dict(sorted(d.items())))
    todos, resto = resumen(casos), resumen(pendientes)
    print(h, len(casos), len(pendientes), todos["maximo"]["H"], resto["maximo"]["H"],
          todos["saltos"], todos["horas"], flush=True)
    return dict(h=h, H=H, todos=todos, pendientes=resto,
                largos=[r for r in pendientes if r["H"] > 10*H]), votos


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--plazo", type=int, required=True)
    args = p.parse_args()
    if not 13 <= args.desde <= args.hasta <= 20 or args.plazo < 0:
        p.error("alturas 13…20 y plazo natural")
    filas, resumen = [], []
    total = defaultdict(Counter)
    for h in range(args.desde, args.hasta+1):
        ficha, votos = medir(args.datos, h, args.plazo)
        resumen.append(ficha)
        for s, c in sorted(votos.items()):
            filas.append(dict(serie=s, fecha="2026-12-17", indice=h, plazo=6*h//5, **c))
            total[s].update(c)
    for s, t in total.items():
        print(s, dict(t))
    for nombre, datos in [("cruce_primer_codigo", filas), ("primer_codigo", resumen)]:
        salida = args.salida/f"{nombre}_20261217.jsonl"
        salida.write_text("".join(json.dumps(d, separators=(",", ":"))+"\n" for d in datos),
                           encoding="utf-8")


if __name__ == "__main__":
    main()
