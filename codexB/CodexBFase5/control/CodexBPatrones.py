"""R53. Representantes y cambios de índice para los 6800 padres.

--padre R muestra el representante y el cambio de índice.
--hacia S permite elegir otro miembro del mismo grupo.
--indice T compara los veredictos concretos de los dos viajeros.
--tabla imprime el cambio de los 6800 padres en CSV.
Sin opciones se verifican la partición, los ajustes y los contrastes.
"""
import argparse
from collections import defaultdict
import csv
from pathlib import Path
import runpy
import sys

C = runpy.run_path(str(Path(__file__).with_name("CodexBPeriodoPropio.py")))
U, M, PADRES, I, V, corte, periodo, pieza, busca = (
    C[n] for n in ("U", "M", "PADRES", "I", "V", "corte", "periodo", "pieza", "busca"))
EMITE = U["EMITE"]
CLASES = (0, 1, 3, 6, 7)
AJUSTE = {0: 991, 1: 799, 3: 1279, 6: 1567, 7: 511}
CORTOS = {i: tuple(r for r in PADRES if EMITE.get(r) == i) for i in CLASES}
PRIMERO = {i: next(r for r in PADRES if r % 9 == i) for i in CLASES}
ADMITE = {t for a, ts in C["CRUCES"].items() for t in ts if I[a][1] == I[t][1]+2}
ESPECIALES = {308863, 310015, 428671, 112255, 113407, 232063}
MODELOS = (27, 667, 111, 447, 33279, 229887, 426495, 492031, 70683, 93951, 97383,
           159487, 162919, 267291, 293991, 332827, 356095, 463899, 487167, 490599,
           529435, 18927, 11935, 8319, 2715, 1791, 4699, 511, 1383, 3375, 16111,
           5223, 159, 24903, 91, 11199, 11931, 308863, 112255)


def sello(x):
    return 4096*V(x) + AJUSTE[x % 9]


def grupo(r):
    b, _ = corte(r)
    i = 3 if r % 9 == 7 else r % 9
    if b in (14, 28):
        return b, r
    if b == 98:
        return b, i, r in EMITE, r in ADMITE, r in ESPECIALES
    return b, i


GRUPOS = defaultdict(list)
for padre in PADRES:
    GRUPOS[grupo(padre)].append(padre)
MODELO = {r: min(rs) for rs in GRUPOS.values() for r in rs}


def cambio(r, s):
    if grupo(r) != grupo(s):
        raise ValueError("Los dos padres pertenecen a grupos distintos")
    if r == s:
        return 0
    # Resolver el sistema más fuerte que exige el lema de transporte
    # y reducir después por el período mínimo del padre de destino.
    gr, pr = I[r]
    gs, ps = I[s]
    u = (gr-gs)*pow(3, -ps-2, 1 << 98) % (1 << 98)
    v = (sello(r)//27-sello(s)//27)*pow(2, -28, 3**23) % 3**23
    d = v + 3**23*((u-v)*pow(3, -23, 1 << 98) % (1 << 98))
    assert 0 <= d < (1 << 98)*3**23
    assert (gr-gs-3**(ps+2)*d) % (1 << 98) == 0
    assert (sello(r)-sello(s+M*d)) % 3**26 == 0
    assert corte(r) == corte(s) and (not corte(r)[0] or pr == ps)
    return d % periodo(s)


def casos(r):
    """Contrastes dirigidos. La prueba universal está en Lean."""
    indices = {0, 1, 2, (1 << 532)+3**14}
    for _, x, y in C["testigos"](r):
        indices.update((x//M, y//M))
    for t in CORTOS[r % 9][:7]:
        indices.add(pieza(t, r, 14).v)
    for t in (327679, 159, 93951, 33279):
        indices.add(pieza(t, r, 28).v)
    if r in EMITE:
        indices.add(pieza(r, PRIMERO[EMITE[r]], 14).u)
    for t in (159, 11935, 11007, 5223):
        for prefijo in ([r], [r, 159]):
            e = U["construye"](C["ruta"](prefijo, t))
            indices.update((e.u, e.u+(1 << (e.b-1)), e.u+(1 << e.b)))
    return indices


def contrasta(r, s, t, d):
    a, b = busca(r+M*t), busca(s+M*(t+d))
    assert (a is None) == (b is None), (r, s, t, d)
    return a, b


def verifica():
    assert len(MODELO) == 6800 and set(MODELO.values()) == set(MODELOS)
    assert len(set(MODELOS)) == len(MODELOS) == len(GRUPOS) == 39
    assert len(ADMITE) == 370
    assert {r for r in PADRES if I[r][1] == 11 and
            4*I[r][0] % 243 in (197, 112, 58, 35, 193, 224, 116, 31, 62)} == {
                r for r in ADMITE if I[r][1] == 11}
    assert {r for r in EMITE if r % 9 in (1, 7) and
            U["trazo"](r, 2)[0] % 4096 == U["PUERTA"][EMITE[r]]} == ESPECIALES
    print("Modelo, bits, tritos, padres representados")
    for s in MODELOS:
        print(s, *corte(s), len(GRUPOS[grupo(s)]))
    pares = descartes = 0
    for r in PADRES:
        s = MODELO[r]
        d = cambio(r, s)
        assert (d+cambio(s, r)) % periodo(r) == 0
        for t in casos(r):
            a, _ = contrasta(r, s, t, d)
            pares += 1
            descartes += a is not None
    print("Padres", len(MODELO), "modelos", len(GRUPOS))
    print("Contrastes de veredictos", pares, "descartes", descartes, "mínimos", pares-descartes)
    for r in (327679, 111, 428671):
        print("Padre", r, "modelo", MODELO[r], "suma", cambio(r, MODELO[r]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--padre", type=int)
    g.add_argument("--tabla", action="store_true")
    p.add_argument("--indice", type=int)
    p.add_argument("--hacia", type=int)
    a = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if a.padre is None and (a.indice is not None or a.hacia is not None):
        p.error("--indice y --hacia requieren --padre")
    if a.tabla:
        salida = csv.writer(sys.stdout, lineterminator="\n")
        salida.writerow(("padre", "modelo", "suma", "bits", "tritos", "periodo"))
        for r in PADRES:
            s = MODELO[r]
            salida.writerow((r, s, cambio(r, s), *corte(r), periodo(r)))
    elif a.padre is None:
        verifica()
    else:
        r, t = a.padre, a.indice
        s = MODELO.get(r) if a.hacia is None else a.hacia
        if r not in I or s not in I or (t is not None and t < 0):
            p.error("Padre desconocido o índice negativo")
        if grupo(r) != grupo(s):
            p.error("Los dos padres pertenecen a grupos distintos")
        d = cambio(r, s)
        print("Padre", r, "destino", s, "suma", d, "período", periodo(r))
        if t is not None:
            for u, n, f in zip((r, s), (t, t+d), contrasta(r, s, t, d)):
                x = u+M*n
                print("Padre", u, "índice", n, "viajero", x)
                if f is None:
                    print("Mínimo en la red de 14 y 28")
                else:
                    y = f.aplica(x)
                    print("Descarte por", y, "del padre", y % M, "en el índice", y//M)


if __name__ == "__main__":
    main()
