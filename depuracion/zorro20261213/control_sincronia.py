"""Fechas relativas por sumidero y representantes para todos los plazos."""
import argparse
import json
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

from control_persistencia import agregar, elegido, fin, hoja, paso, valor
from control_regreso_total import exigir, factor
from control_terceros import bajar
from control_transicion import enteros


def reducir(a):
    d = 0
    while a % 16 == 3:
        a = 6*(a//16)+1
        d += 1
    u = int(a % 32 == 23)
    a >>= u
    if a % 16 == 11:
        return a//16, d, u


def contiene(a, c):
    if a <= c:
        return a == c
    if a % 2 == 0 and contiene(a//2, c):
        return True
    if a % 3 == 2 and contiene((2*a-1)//3, c):
        return True
    if a % 4 == 1 and contiene((3*a+1)//4, c):
        return True
    return a % 2 == 1 and fin(a) % 4 == 1 and contiene(a//2, c)


@lru_cache(maxsize=100000)
def llegada(a):
    for j in range(1025):
        if a == 1:
            return j
        a = paso(a)
    raise ArithmeticError(a)


def certificar(v, H, candidato, n, s, tiempos, cuenta):
    c, z = 24*n+17, 27*n+20
    x = a = valor(v)
    pares = 0
    primera = None
    salida = None
    for j in range(1025):
        if j == H+1:
            exigir(candidato == a, (v, a))
        if a == z and primera is None:
            primera = j, pares
        if a == 1:
            break
        b = paso(a)
        if salida is None and j >= H:
            r = reducir(a)
            acierto = r is not None and r[0] == n
            exigir(acierto == contiene(b, c), (v, a, c))
            if acierto:
                _, d, u = r
                i = j+1
                J = i+3*d+(1 if u else 3)
                K = i+3*d+u+3
                salida = i, J, K
                esperados = pares+2*d+u+1
                exigir((5*(2*c+1 if u else c)-1)*8**d == (5*b-1)*3**d, (v, b))
                cuenta[f"u{u}"] += 1
                cuenta["profundos"] += int(d > 0)
                cuenta["d_max"] = max(cuenta["d_max"], d)
                cuenta["demora_max"] = max(cuenta["demora_max"], K-i)
        pares += int(a % 2 == 0)
        a = b
    exigir(a == 1 and salida and primera == (K, esperados), (v, s, salida, primera))
    exigir(j == K+llegada(z) and llegada(s) == factor(s+1, 2)[0]+2+llegada(z), (x, s))
    exigir((i-H if i <= H+5 else None) == tiempos.pop(v, None), (v, i))
    cuenta["lados"] += 1
    cuenta["plazo"] += int(i <= H+5)
    cuenta["salida_max"] = max(cuenta["salida_max"], i-H)
    return salida


def conjunto(a):
    return {t for t, _ in bajar(a)}


def activos(n):
    w = 18*n+13
    a = paso(w)
    b = conjunto(w)
    c = conjunto(a)
    indices = [0]
    if c-b:
        indices.append(1)
    if 1 not in b | c:
        return indices+[2]
    for _ in range(llegada(a)):
        a = paso(a)
        if conjunto(a) - (b | c):
            return indices+[2]
    return indices


def coste(fechas, indices):
    grupos = []
    for j in indices:
        m = min(f[j] for f in fechas.values())
        grupos.append({v for v, f in fechas.items() if f[j] == m})
    if set.intersection(*grupos):
        return 1
    if len(grupos) == 3 and all(not grupos[j] & grupos[j-1] for j in range(3)):
        return 3
    return 2


def medir(h, d, p, q, ejemplos, registros):
    L, H = 2 << h, 6*h//5
    datos = {s: (w, m, total) for s, w, m, total, *_ in enteros(p/f"base{h}") if s != 1}
    tiempos = {v: min(f[2::3]) for v, m, *f in enteros(q/f"hojas{h}_5")}
    grupos = defaultdict(dict)
    for v, s, candidato in enteros(d/f"grupos{h}"):
        exigir(v not in grupos[s] and s != 1, v)
        grupos[s][v] = candidato
    exigir(datos.keys() == grupos.keys(), h)
    cuenta = Counter()
    ternas, ganadores, minimos = [], [], []
    for s, grupo in grupos.items():
        w, m, total = datos[s]
        exigir(m == min(grupo) and total == len(grupo), (s, h))
        exigir(w == min((v for v in grupo if elegido(v)), default=-1), w)
        n, resto = divmod(fin(s)-27, 36)
        exigir(n >= 0 and resto == 0 and hoja(16*n+11) == s, s)
        fechas = {v: certificar(v, H, a, n, s, tiempos, cuenta) for v, a in grupo.items()}
        terna = coste(fechas, [0, 1, 2])
        reales = activos(n) if terna > 1 else None
        exacto = coste(fechas, reales) if reales else 1
        cuenta["componentes"] += 1
        cuenta["varios"] += int(total > 1)
        cuenta[f"terna{terna}"] += 1
        cuenta[f"real{exacto}"] += 1
        ternas.append((terna > 1, exacto > 1))
        if terna >= 2:
            print(h, s, n, exacto, ''.join(map(str, reales)), *(f"{v},{i},{j},{k}"
                  for v, (i, j, k) in fechas.items()), file=ejemplos)
        if L <= w < 2*L:
            cuenta["minimos"] += 1
            cuenta["varios_min"] += int(total > 1)
            cuenta[f"min{exacto}"] += 1
            mejor = [min(f[j] for f in fechas.values()) for j in range(3)]
            cuenta["gana_I"] += int(mejor[0] == fechas[w][0])
            cuenta["gana_K"] += int(mejor[2] == fechas[w][2])
            if fechas[w] == tuple(mejor):
                gana = True
            else:
                gana = all(fechas[w][j] == mejor[j] for j in (reales or activos(n)))
            ganadores.append((fechas[w][0] == mejor[0], fechas[w][2] == mejor[2]))
            minimos.append((total > 1, not gana))
            cuenta["gana_todo"] += int(gana)
            cuenta["extra_max"] = max(cuenta["extra_max"], fechas[w][2]-mejor[2])
    exigir(not tiempos, h)
    agregar(registros, "sincronia_fechas", h, H, ternas)
    agregar(registros, "sincronia_primero", h, H, ganadores)
    agregar(registros, "sincronia_relevo", h, H, minimos)
    return cuenta


def main():
    analizador = argparse.ArgumentParser()
    for nombre in ("grupos", "base", "hojas", "ejemplos", "cruce"):
        analizador.add_argument(nombre, type=Path)
    analizador.add_argument("inicio", type=int)
    analizador.add_argument("fin", type=int)
    args = analizador.parse_args()
    claves = ("lados plazo salida_max u0 u1 profundos d_max demora_max componentes varios "
              "terna1 terna2 terna3 real1 real2 real3 minimos varios_min min1 min2 min3 "
              "gana_I gana_K gana_todo extra_max").split()
    print("h", *claves)
    filas, registros = [], []
    with args.ejemplos.open("w", encoding="ascii") as ejemplos:
        for h in range(args.inicio, args.fin+1):
            fila = medir(h, args.grupos, args.base, args.hojas, ejemplos, registros)
            filas.append(fila)
            print(h, *(fila[k] for k in claves), flush=True)
    with args.cruce.open("w", encoding="ascii") as archivo:
        for fila in registros:
            print(json.dumps(fila, separators=(",", ":")), file=archivo)
    print("total", *((max if k.endswith("_max") else sum)(f[k] for f in filas) for k in claves))


if __name__ == "__main__":
    main()
