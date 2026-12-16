"""Conexión por terminales, primera salida y reducción a códigos impares."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from contraste_huellas import prefijo
from control_quince_doble import exigir, t, valores
from control_terminales import guardar, hojas, leer


def origen(v):
    return valores(v//2)[v % 2]


def codigo(l):
    return 2*(l//9)+1 if l % 9 == 2 else 2*l


def elegido(v):
    k, b = divmod(v, 2)
    if b:
        return k % 8 in (3, 5, 7)
    return k == 0 or (k % 9 != 2 and k % 8 in (1, 5, 7))


def indice(s):
    return s//3 if s % 3 == 0 else s//6


def nucleo(s):
    a = s
    while a % 8 == 7:
        a = t(a)
    exigir(a % 16 == 11, s)
    return t(a)


def baja(inicios):
    cola = list(inicios)
    vistos = set()
    while cola:
        a = cola.pop()
        if a in vistos:
            continue
        vistos.add(a)
        if a <= 1:
            continue
        if a % 3 == 2:
            cola.append((2*a-1)//3)
        if a % 4 == 1:
            cola.append((3*a+1)//4)
        u = a+1
        while u % 2 == 0:
            u = 3*(u//2)
        if not a % 2 or u % 4 == 1:
            cola.append(a//2)
    return vistos


def relacion(v, H):
    return set().union(*(hojas(a) for a in prefijo(origen(v), H)))


def literal(H, originales, nuevos, general):
    # Incidencias completas y grupos por recorrido en anchura.
    L = 8192
    red = []
    por_hoja = defaultdict(list)
    usados = set()
    for v in range(2*L):
        usados.update(prefijo(origen(v), H))
        red.append(relacion(v, H))
        for s in red[-1]:
            por_hoja[s].append(v)
    usados = baja(usados)
    elegidos = {codigo(l) for l in range(9*L) if not l or l % 8 in (1, 5, 7)}
    exigir({v for v in range(2*L) if elegido(v)} == {v for v in elegidos if v < 2*L}, H)
    grupos = {}
    propia = []
    total = solos = grande = 0
    for v in range(2*L):
        if v in grupos:
            continue
        total += 1
        puntos = {v}
        cola = [v]
        etiquetas = set()
        for w in cola:
            for s in red[w]-etiquetas:
                etiquetas.add(s)
                for u in por_hoja[s]:
                    if u not in puntos:
                        puntos.add(u)
                        cola.append(u)
        sin = [s for s in etiquetas if s == 1 or nucleo(s) not in usados]
        exigir(len(sin) == 1, (v, sin))
        r = sin[0]
        if r == 1:
            grande = len(puntos)
        solos += len(puntos) == 1
        for w in puntos:
            grupos[w] = r, v, len(puntos), len(etiquetas)
        if puntos & elegidos:
            m = min(puntos & elegidos)
            if m >= L:
                propia.append((m, v, len(puntos), len(etiquetas), r))
        for s in etiquetas:
            exigir(elegido(codigo(indice(s))) and s in hojas(9*indice(s)+2), s)
            if s != 1 and s != r:
                # La menor hoja de la rama derecha también debe estar en el grupo.
                a = nucleo(s)
                exigir(a in usados and min(hojas((3*a+1)//4)) in etiquetas, s)
    exigir(sorted(propia) == nuevos, (H, "elegidos"))
    exigir((len(por_hoja), total, solos, grande) == general, (H, "grupos"))
    exigir(all(grupos[v] == (r, m, l, j) for v, r, m, l, j, *_ in originales), H)
    print("Literal", H, len(usados), len(por_hoja), total, solos, grande, flush=True)


def pares(a, tope):
    p = 0
    for i in range(tope+1):
        if a == 1:
            return i, p
        p += a % 2 == 0
        a = t(a)
    raise ArithmeticError((a, tope))


def bordes(maximo):
    for k in range(maximo+1):
        x, y = valores(k)
        h = hojas(x)
        if k % 8 == 7:
            exigir(t(t(t(x))) == 9*((9*k+1)//8)+2, k)
        if k % 3 == 0:
            exigir(t(t(9*(4*k//3)+2)) == x, k)
        if k % 9 == 2:
            exigir(81*(k//9)+20 == x, k)
        if k % 9 == 8:
            exigir(t(t(t(9*((8*k-1)//9)+2))) == x, k)
        if k % 27 == 7:
            exigir(t(t(t(t(81*((16*k-4)//27)+20)))) == x, k)
        if k % 27 == 15:
            exigir(t(t(81*((4*k-6)//27)+20)) == x, k)
        if k % 81 == 41:
            exigir(t(t(t(t(t(81*((32*k-16)//81)+20))))) == x, k)
        distinguidos = [s for s in (3*k, 6*k+1) if s and hojas(s) == {s}]
        exigir(len(distinguidos) == int(not k or k % 8 in (1, 5, 7)), k)
        exigir(all(s in h and indice(s) == k for s in distinguidos), k)
        exigir(all(indice(s) <= k for s in hojas(6*k+1)), k)
        exigir(elegido(codigo(k)) == (not k or k % 8 in (1, 5, 7)), k)
        exigir(y == origen(2*k+1) and x == origen(codigo(k)), k)
        if k % 4096 == 0:
            hojas.cache_clear()
    print("Bordes de 0 a", maximo, flush=True)


def aislamiento(v, L, H):
    k = v//2
    if v % 2 == 0:
        exigir(k % 8 != 7 or 9*k+1 >= 8*L, v)
        exigir(k % 3 != 0 or 4*k >= 3*L, v)
        exigir(k % 9 not in (2, 8) and k % 27 not in (7, 15) and k % 81 != 41, v)
        return
    exigir(all(2*a+1 >= 9*L+2 for a in prefijo(origen(v), H)), v)
    for s in relacion(v, H):
        l = indice(s)
        exigir(l >= L and (l % 9 != 2 or l >= 9*L+2 or l == 9*k+2), (v, s, l))


def fila(h, H, j, datos, anteriores, tope, general, f, g):
    L = 2 << h
    clave = f"{h}_{j}"
    r = leer(datos/("r"+clave))
    q = leer(datos/("q"+clave))
    p = leer(datos/("p"+clave))
    o = leer(datos/("o"+clave))
    v = leer(anteriores/("v"+clave))
    c = leer(anteriores/("c"+clave))
    faltan = leer(datos/("f"+clave))
    exigir(faltan == [(u, a[0]) for u, d, *a in c if not d], clave)
    exigir(o == [a[:3] for a in p] and len({a[0] for a in p}) == len(p), clave)
    exigir(len(r) == len(q) == len(c) == len(v), clave)
    etiquetas, flechas, grupos, solos, longitud, grande = general
    exigir(etiquetas == flechas+grupos, clave)
    if h == 12:
        literal(H, r, p, (etiquetas, grupos, solos, grande))
    rec = Counter()
    antiguos = {w for w, _ in faltan}
    siguientes = {w for w, *_ in p}
    minimo = set()
    raices = {}
    maximo = 0
    for j0, (fila_r, fila_q, fila_v, fila_c) in enumerate(zip(r, q, v, c)):
        u, s, m, l, b, d, s0, i = fila_r
        u1, m1, l1, i1, completo, reducido = fila_q
        u2, n, _, _, i0, z = fila_v
        u3, dist, *_ = fila_c
        exigir(u == u1 == u2 == u3 and (m, l, i) == (m1, l1, i1), (clave, u))
        exigir((not dist) == (m//2 == u//2) == (u in antiguos), u)
        exigir((i < 0 or H < i0 <= i <= n) and (i0 < 0) == (not z) == (not s0), u)
        exigir((i0 == i and i > 0) == (s == s0), u)
        exigir(bool(reducido) == (s0 > 0 and s0 != s) and completo <= reducido, u)
        exigir((s == 1) == (m == 0) and d <= longitud, u)
        reloj, e = pares(origen(u), tope)
        maximo = max(maximo, reloj)
        if s not in raices:
            raices[s] = pares(s, tope)[1]
        exigir(e >= d+raices[s], u)
        if j0 % 1024 == 0:
            hojas.cache_clear()
        rec["salidas"] += i > 0
        if u in antiguos:
            exigir(i > 0 and s != 1 and indice(s) >= u//2 and codigo(indice(s))//2 >= u//2, u)
            minimo.add(s)
            rec["izquierda"] += u % 2 == 0
            if l == 1:
                rec["solos"] += 1
                rec["solos_x"] += u % 2 == 0
                aislamiento(u, L, H)
        elif i0 > 0:
            rec["falsos"] += 1
            rec["completo"] += completo
            rec["reducido"] += reducido
            tipo = "misma" if i == i0 else "despues" if i > 0 else "uno" if s == 1 else "otro"
            rec[tipo] += 1
            if tipo in ("despues", "otro") or rec[tipo] == 1:
                print(h, H, u, m, n, i0, i, s0, s, z, tipo, file=g)
    exigir(maximo <= tope and rec["falsos"] == sum(rec[n] for n in ("uno", "otro", "misma", "despues")), clave)
    exigir(rec["falsos"] == rec["reducido"]+rec["misma"], clave)
    nuevos = Counter()
    for u, m, l, b, s in p:
        exigir(L <= u < 2*L and elegido(u) and m <= u and s != 1, u)
        exigir((m//2 == u//2) == (u in antiguos), u)
        exigir(m == u or (m % 2 and not elegido(m)), (u, m))
        nuevos["x"] += u % 2 == 0
        nuevos["solos"] += l == 1
        nuevos["solos_x"] += l == 1 and not u % 2
        nuevos["anterior"] += m//2 < u//2
        nuevos["derecho_residuo"] += u % 2 and (u//2) % 8 == 3
    exigir(len({a[4] for a in p}) == len(p), clave)
    exigir(nuevos["anterior"] == len(siguientes-antiguos), clave)
    print(h, H, "candidatos", len(r), "máximo T", maximo, "mínimos", len(minimo), dict(rec), flush=True)
    print(h, H, "impares", len(p), "comunes", len(antiguos & siguientes), dict(nuevos), flush=True)
    guardar(f, "grupos_sumideros", h, H, grupos, solos, len(minimo), rec["solos"])
    guardar(f, "salida_sumideros", h, H, len(r), len(antiguos), rec["salidas"], len(antiguos))
    guardar(f, "fecha_sumideros", h, H, rec["falsos"], rec["misma"], rec["misma"]+rec["despues"], rec["misma"])
    guardar(f, "valor_sumideros", h, H, rec["falsos"], rec["completo"], rec["reducido"], rec["completo"])
    guardar(f, "uno_sumideros", h, H, rec["falsos"], rec["uno"], rec["uno"]+rec["otro"], rec["uno"])
    guardar(f, "aislados_sumideros", h, H, len(antiguos), rec["izquierda"], rec["solos"], rec["solos_x"])
    guardar(f, "induccion_impares", h, H, L, len(antiguos), len(siguientes), len(antiguos & siguientes))
    guardar(f, "aislados_impares", h, H, len(p), nuevos["x"], nuevos["solos"], nuevos["solos_x"])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("anteriores", type=Path)
    p.add_argument("tope", type=int)
    p.add_argument("maximo", type=int)
    p.add_argument("cruce", type=Path)
    p.add_argument("ejemplos", type=Path)
    a = p.parse_args()
    bordes(a.maximo)
    sumas = leer(a.datos/"sumideros.log")
    chequeo = leer(a.datos/"contraste.log")
    exigir(len(sumas) == len(chequeo) == 8 and [r[:2]+r[4:6]+r[7:] for r in sumas] == chequeo, "resumen")
    totales = {(h, H): r for h, H, *r in sumas}
    with a.cruce.open("w", encoding="ascii", newline="\n") as f, a.ejemplos.open("w", encoding="ascii", newline="\n") as g:
        for h, H in ((12, 12), (16, 16), (20, 24), (21, 25)):
            for j in (0, 5):
                fila(h, H+j, j, a.datos, a.anteriores, a.tope, totales[h, H+j], f, g)


if __name__ == "__main__":
    main()
