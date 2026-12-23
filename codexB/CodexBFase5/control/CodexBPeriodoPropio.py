"""R52. Período mínimo y descarte por padre para las piezas de 14 y 28.

Sin opciones verifica la clasificación y las parejas de testigos.
--padre R muestra el período y ejemplos del último dígito necesario.
--padre R --indice T o --entero X reduce hasta el mínimo de esta red.
--tabla imprime los 6800 cortes en CSV.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import runpy
import sys

RED = runpy.run_path(str(Path(__file__).with_name("CodexBRedCorta.py")))
U = RED["R"]
M, PADRES, I, V, pieza, construye, anteriores, trazo = (
    U[k] for k in ("M", "PADRES", "ORIGEN", "V", "pieza", "construye", "anteriores", "trazo"))
COEF = {5147: (27, 35), 28415: (81, 77), 31847: (27, 31)}
CUATRO = {33279: 1959, 229887: 15519, 426495: 21787, 492031: 7327}
RECUENTO = {(0, 23): 4038, (14, 23): 4, (28, 67): 13, (42, 23): 120, (98, 23): 2625}


def opuesto(r):
    h = r % 65536
    return (h == 5147 or (h == 28415 and r % 9 != 3)
            or (h == 31847 and r % 9 != 7))


def corte(r):
    g, p = I[r]
    if opuesto(r):
        return 28, 67
    if p == 11:
        return 98, 23
    if p == 12 and (4*g) % 729 in (77, 158, 320, 563, 644):
        return 42, 23
    if r % 65536 == 33279 and r % 9 != 7:
        return 14, 23
    return 0, 23


def periodo(r):
    b, k = corte(r)
    return (1 << b)*3**k


def encaja(t, r):
    if not opuesto(r):
        return False
    k, c = COEF[r % 65536]
    return (4*I[t][0] - k*r - c) % (9*k) == 0


OPUESTOS = tuple(r for r in PADRES if opuesto(r))
CRUCES = {r: tuple(t for t in PADRES if encaja(t, r)) for r in OPUESTOS}


def tramos(x, limite):
    """La única salida de la lectura abierta, contando pasos T."""
    ruta = []
    yield x, ruta
    while limite >= 14:
        z = U["siguiente14"](x)
        d = 14
        if z is None:
            if limite < 28:
                return
            z, d = U["R"]["siguiente"](x), 28
        if z is None:
            return
        ruta = ruta + [(x % M, z % M, d)]
        yield z, ruta
        x, limite = z, limite-d


def busca(x):
    """Certificado para un índice y para toda su subfamilia.

    Primero se pregunta por las dos entradas. En los padres con
    límite cero se acaba ahí. Para el resto se examinan los cruces.
    """
    if x <= 0 or x % M not in I:
        raise ValueError("Se requiere un entero positivo de los 6800 padres")
    r = x % M
    b, k = corte(r)
    d = periodo(r)
    u = x % (M*d)
    for z, ida in tramos(u, b):
        a, l = anteriores(z)
        if ida and (a is None or l is None):
            # Retroceder por donde se llegó repite un cruce anterior.
            continue
        h = RED["enlace"](ida).h
        cola = [(z, [], 0, 0)]
        while cola:
            w, vuelta, pasos, tritos = cola.pop()
            for e, y in zip((14, 28), anteriores(w)):
                if y is None or pasos+e > 126:
                    continue
                if not vuelta and ida and ida[-1][2] == e:
                    continue
                arco = y % M, w % M, e
                v = tritos + pieza(*arco).h
                if v > h+k:
                    continue
                if y < u:
                    c = RED["formula"](u, y, z, ida, [arco]+vuelta)
                    assert d % c.origen.paso == 0 and c.aplica(x) < x
                    return c
                cola.append((y, [arco]+vuelta, pasos+e, v))
    return None


def minimo(x):
    while True:
        c = busca(x)
        if c is None:
            return x
        x = c.aplica(x)


def ejemplo23(r):
    # T^16 del destino se anula módulo cuatro. El origen es del 327679.
    e = pieza(327679, r, 28)
    g, p = I[r]
    n = -(g+3**(p+2)*e.v)*pow(3, -(p+25), 4) % 4
    y = r+M*(e.v+3**23*n)
    assert e.h == 23 and trazo(y, 16)[0] % 4 == 0
    return y, y+M*((1 << 99)*3**22)


def ruta(antes, t):
    lista = antes+[t, 33279]
    return [(x, y, 28) for x, y in zip(lista, lista[1:])]+[(33279, 3375, 14)]


def ejemplo28(r):
    t = next(t for t in CRUCES[r] if I[t][1]+2 == I[r][1])
    e = construye(ruta([327679, 159, 159], t))
    x = U["R"]["anterior"](3375+M*e.v)
    assert x % M == r
    return x


def ejemplo14(r):
    e = pieza(CUATRO[r], 3375, 28)
    x = U["anterior14"](3375+M*e.v)
    assert x % M == r
    return x


def ejemplo_largo(r):
    # Anular los seis tritos posteriores a r%9 excluye las dos entradas.
    l = ruta([r, 159], 11935) if I[r][1] == 11 else ruta([], r)
    e = construye(l)
    n = -(r//9+65536*e.u)*pow(2, -16-e.b, 729) % 729
    x = r+M*(e.u+(n << e.b))
    assert e.b == corte(r)[0] and x % 6561 < 9
    return x


def testigos(r):
    b, k = corte(r)
    if b:
        if b == 14:
            x = ejemplo14(r)
        elif b == 28:
            x = ejemplo28(r)
        else:
            x = ejemplo_largo(r)
        yield "bit", x, x+M*(periodo(r)//2)
    if k == 67:
        yield "trito", x, x+M*(periodo(r)//3)*2
    else:
        yield "trito", *ejemplo23(r)


def confirma(r, tipo, x, y):
    """Verificación con la búsqueda R50, el trazado de C y la prueba local."""
    d = periodo(r)
    b, h = corte(r)
    p = 2 if tipo == "bit" else 3
    assert x % M == y % M == r and (y-x) % (M*d//p) == 0 and (y-x) % (M*d) != 0
    c = busca(x)
    assert c is not None and busca(y) is None
    assert c.origen.b <= b and c.origen.h <= h
    assert RED["elige"](x) is not None and RED["elige"](y) is None
    assert busca(x+M*d) == c and busca(y+7*M*d) is None
    for n in (0, c.origen.fila(x), 2**121+37):
        RED["confirma"](c, n)
    return c


def comprueba():
    assert len(PADRES) == len(set(PADRES)) == 6800
    grupos = Counter(map(corte, PADRES))
    assert grupos == RECUENTO
    assert {r for r in PADRES if corte(r)[0] == 14} == set(CUATRO)
    print("Bits, tritos, padres y período mínimo en el índice t")
    for (b, k), n in sorted(grupos.items()):
        print(b, k, n, (1 << b)*3**k)
    print("Padres opuestos, cabecera, módulo, resto, previos, con diferencia dos")
    previos = set()
    for r, ts in sorted(CRUCES.items()):
        k, c = COEF[r % 65536]
        cortos = sum(I[r][1] == I[t][1]+2 for t in ts)
        print(r, r % 65536, 9*k, (k*r+c) % (9*k), len(ts), cortos)
        assert cortos > 0 and not previos.intersection(ts)
        previos.update(ts)
    assert len(previos) == 720
    cambios = Counter()
    for r in PADRES:
        for tipo, x, y in testigos(r):
            c = confirma(r, tipo, x, y)
            if tipo == "trito":
                assert c.menor.r == 327679
            cambios[tipo] += 1
        for t in (0, 1, 2, 3**101+2**151):
            x = r+M*t
            assert (busca(x) is None) == (RED["elige"](x) is None)
    assert cambios == {"bit": 2762, "trito": 6800}
    print("Cambios de veredicto verificados en el último bit", cambios["bit"])
    print("Cambios de veredicto verificados en el último trito", cambios["trito"])
    print("En los 6800 testigos ternarios el descarte procede del 327679")
    print("Contraste con R50 en cuatro índices adicionales por padre conforme")


def muestra(r, t):
    b, k = corte(r)
    print("Padre", r, "bits", b, "tritos", k, "período", periodo(r))
    if t is None:
        for tipo, x, y in testigos(r):
            c = confirma(r, tipo, x, y)
            print("Último", tipo, "índice descartado", x//M, "por el padre", c.menor.r,
                  "e índice mínimo en la red", y//M)
        return
    x = r+M*t
    print("Índice", t, "residuo para decidir", t % periodo(r))
    c = busca(x)
    if c is not None:
        n = c.origen.fila(x)
        _, y, z = RED["confirma"](c, n)
        print("Descarte por", y, "V común", V(z), "fila", n)
        print("Pasos T", RED["enlace"](c.ida).b, "y", RED["enlace"](c.vuelta).b)
        for nombre, recta in (("Candidato", c.origen), ("Menor", c.menor), ("Final", c.comun)):
            print(nombre, "padre", recta.r, "índice",
                  f"{recta.u} + 2^{recta.b} * 3^{recta.h} * n")
    print("Menor de la red de 14 y 28", minimo(x))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--entero", type=int)
    g.add_argument("--padre", type=int)
    g.add_argument("--tabla", action="store_true")
    p.add_argument("--indice", type=int)
    a = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    if a.indice is not None and a.padre is None:
        p.error("--indice requiere --padre")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if a.tabla:
        salida = csv.writer(sys.stdout, lineterminator="\n")
        salida.writerow(("padre", "peso16", "bits", "tritos", "periodo_t"))
        for r in PADRES:
            salida.writerow((r, I[r][1], *corte(r), periodo(r)))
    elif a.padre is not None or a.entero is not None:
        t, r = (a.indice, a.padre) if a.entero is None else divmod(a.entero, M)
        if r not in I or (t is not None and t < 0):
            p.error("Padre desconocido o índice negativo")
        muestra(r, t)
    else:
        comprueba()


if __name__ == "__main__":
    main()
