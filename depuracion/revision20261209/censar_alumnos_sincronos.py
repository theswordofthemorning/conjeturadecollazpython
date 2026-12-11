"""Cruza el censo de Vicuñas con los mínimos de las fibras de fecha y peso."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache

from censar_encuentros_menores import mejores_palabras
from cotejar_brecha import paso
from criba_predecesoras import construir


def palabras_lideres(k):
    lideres, etiquetas = set(), set()
    for x in range(1 << k):
        s = palabra = 0
        for _ in range(k):
            bit = x % 2
            palabra = 2*palabra + bit
            s += bit
            x = paso(x)
        if (s, x) not in etiquetas:
            lideres.add(palabra)
            etiquetas.add((s, x))
    return lideres


def cruzar(k, plazo, b, libres, lideres, detalle=False):
    modulo = 3**b
    iniciales = Counter(r % modulo for r in libres)
    mejores, corte = mejores_palabras(b)
    assert all(mejores[r] == (0, 0, 0) for r in iniciales)
    estados = {(0, r, 0, 0): m for r, m in iniciales.items()}
    inverso = pow(2, -1, modulo)
    for j in range(1, plazo + 1):
        # El cuarto componente conserva la palabra hasta el plazo k.
        # Después distingue líderes, descartados nuevos y la rampa de dos divisiones.
        siguientes = defaultdict(int)

        @lru_cache(None)
        def avanzar(s, resto, aditivo, bit):
            nuevo_s = s + bit
            if 3**nuevo_s < 2**j:
                return None
            nr = ((3*resto+1 if bit else resto)*inverso) % modulo
            h, l, mayor = mejores[nr]
            diferencia = 3**nuevo_s * 2**l - 3**h * 2**j
            termino = (3*aditivo+2**(j-1) if bit else aditivo) if j <= corte else 0
            if diferencia < 0 or (diferencia == 0 and mayor > termino):
                return None
            return nuevo_s, nr, termino if j < corte else 0

        for (s, resto, aditivo, memoria), peso in estados.items():
            for bit in (0, 1):
                respuesta = avanzar(s, resto, aditivo, bit)
                if respuesta is None:
                    continue
                marca = memoria
                if j <= k:
                    marca = 2*memoria + bit
                    if j == k:
                        bits = format(marca, f"0{k}b")
                        t = len(bits) - len(bits.lstrip("1"))
                        rampa = t >= 4 and bits[t:t+2] == "00"
                        if marca in lideres:
                            marca = 0
                        elif rampa:
                            marca = 2
                        else:
                            marca = 3 + marca if detalle else 1
                siguientes[(*respuesta, marca)] += peso
        estados = siguientes
        avanzar.cache_clear()
    totales = Counter()
    for (*_, marca), v in estados.items():
        totales[marca] += v
    externas = {palabra-3: v for palabra, v in totales.items() if palabra >= 3}
    return totales[0], totales[1] + sum(externas.values()), totales[2], externas


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--relojes", required=True, type=int, nargs="+")
    p.add_argument("--plazo", required=True, type=int)
    p.add_argument("--impares", type=int, default=7)
    p.add_argument("--detalle", action="store_true")
    args = p.parse_args()
    if not 1<=args.impares<=7 or not all(1<=k<=args.plazo<=37 for k in args.relojes):
        p.error("Se requiere 1≤k≤plazo≤37 y 1≤impares≤7.")
    modulo, testigos, posibles = construir(9)
    assert posibles == set(testigos) and len(posibles) == 9145
    libres = set(range(modulo)) - posibles
    for k in args.relojes:
        lideres = palabras_lideres(k)
        quedan, fuera, rampa, detalle = cruzar(k, args.plazo, args.impares, libres, lideres, args.detalle)
        ganancia = fuera + rampa
        if args.plazo == 32 and args.impares == 7:
            assert quedan + ganancia == 273730833988
        print(f"k={k}, líderes={len(lideres)}, antes={quedan+ganancia}, "
              f"ganancia={ganancia}, rampa={rampa}, fuera={fuera}, quedan={quedan}, módulo={modulo*2**args.plazo}")

        if detalle:
            print("  Palabras fuera de rampa con descendientes supervivientes:", len(detalle))
            print("  Palabra y clases a plazo completo:", sorted(detalle.items())[:20])


if __name__ == "__main__":
    main()
