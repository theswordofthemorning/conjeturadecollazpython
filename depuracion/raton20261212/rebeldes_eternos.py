# Fase 2 «Ratón con Collatz» · 12-12-2026 · el núcleo duro de los rebeldes.
#
# Clases candidatas: N que imita a un negativo x en sus a primeras preguntas
# (N = x mod 2^a) con un resto rho fijo módulo 3^b. El caso x = -1 son los N que
# terminan en a unos en binario. Mientras duran los unos, N sube: tras j preguntas
# llega a y_j = 3^j 2^(a-j) s - 1, que deja resto -1 al dividir por 3^j. Las
# cadenas hacia atrás desde y_j imitan entonces a las del -1, y desde el -1 el
# árbol de antepasados no baja. La cuenta da:
#   * una regla que sale de y_j (j >= 1) necesita 1 + 0,369 j <= dobles <= 0,585 b;
#   * con b = 2 (módulo 9) eso es imposible para todo j >= 1, y la única salida
#     es mirar hacia atrás desde N (DII, el gemelo (8N-5)/9), que exige rho = 4.
# Como las reglas posibles dependen solo de las primeras ~1,6 b preguntas y de
# rho, revisar hasta A_MAX >> 1,6 b cubre todas las profundidades.
#
# Segunda parte (medición, sin prueba escrita): los otros fantasmas de la casa,
# -5 y -17 (ciclos de los negativos), y como contraste -9, -13 y -25, con módulo 9.
# El programa busca reglas con cualquier t0 (no solo t0 = 0).
#
# Tercera parte (medición): todos los negativos del -1 al -40, con módulo 9, y el
# ciclo al que llega cada uno, dado por su elemento de menor valor absoluto.
#
# Uso: python -B -X utf8 rebeldes_eternos.py

import contraofensiva as c

A_MAX = 34
POTENCIAS = [2, 3, 4]
DOBLES = 6             # más que 0,585 b para b <= 4: la búsqueda es exhaustiva
FANTASMAS = [-5, -17]
CONTRASTE = [-9, -13, -25]
BARRIDO = 40           # tercera parte: negativos del -1 al -BARRIDO


def clase_que_imita(a, x, b, rho):
    # r con r = x mod 2^a y r = rho mod 3^b, 0 <= r < 2^a 3^b
    base = x % 2 ** a
    for k in range(3 ** b):
        r = base + 2 ** a * k
        if r % 3 ** b == rho:
            return 2 ** a * 3 ** b, r
    return None


def revisar(x, b, desde):
    # Para cada resto rebelde rho módulo 3^b: primera profundidad con regla, o None.
    caidas = []
    eternas = []
    for rho in range(3 ** b):
        if rho % 3 == 2:
            continue                       # resto 2 al dividir por 3: no es rebelde
        primera = None
        for a in range(desde, A_MAX + 1):
            M, r = clase_que_imita(a, x, b, rho)
            res = c.examinar(M, a, r)
            if res is not None:            # cualquier regla, aunque valga desde t0 > 0
                primera = (a, res[1], res[2], res[0])
                break
        if primera is None:
            eternas.append(rho)
        else:
            caidas.append((rho, primera))
    return caidas, eternas


def ciclo_de(x):
    # Sigue a x < 0 hasta que se repite; devuelve el elemento de menor valor
    # absoluto del ciclo al que llega (-1, -5 o -17 en este barrido).
    vistos = []
    while x not in vistos:
        vistos.append(x)
        x = c.T(x)
    return max(vistos[vistos.index(x):])


def mostrar(eternas, total):
    texto = eternas if len(eternas) <= 12 else str(eternas[:12])[:-1] + ", ...]"
    return "(%d de %d): %s" % (len(eternas), total, texto)


if __name__ == "__main__":
    c.MAX_DOBLES = DOBLES
    print("Parte 1: los que imitan al -1 (terminan en a unos)")
    for b in POTENCIAS:
        caidas, eternas = revisar(-1, b, 2)
        print("módulo 3^%d = %d | restos que caen (resto, profundidad, punto j, cadena, t0):"
              % (b, 3 ** b), caidas)
        print("   resisten a toda profundidad hasta", A_MAX, mostrar(eternas, len(eternas) + len(caidas)))
    print("Ejemplos: 63 = 111111 (binario) = 7 * 9; 4095 = 2^12 - 1 = 455 * 9;",
          "262143 = 2^18 - 1 = 29127 * 9")
    print("Parte 2: otros negativos, con módulo 9 (medición)")
    for x in FANTASMAS + CONTRASTE:
        caidas, eternas = revisar(x, 2, 3)
        papel = "fantasma" if x in FANTASMAS else "contraste"
        print("x = %d (%s) | resisten hasta %d %s | caen: %s"
              % (x, papel, A_MAX, mostrar(eternas, len(eternas) + len(caidas)), caidas))
    print("Ejemplos: 27 = 32 - 5 imita al -5 cinco preguntas; 111 = 128 - 17 imita al -17 siete")
    print("Parte 3: negativos del -1 al -%d, con módulo 9 (medición)" % BARRIDO)
    con_eternas = []
    for x in range(-1, -BARRIDO - 1, -1):
        caidas, eternas = revisar(x, 2, 2)
        if eternas:
            con_eternas.append((x, ciclo_de(x), eternas))
    ciclos = sorted(set(ciclo_de(x) for x in range(-1, -BARRIDO - 1, -1)), reverse=True)
    print("ciclos a los que llegan (elemento de menor valor absoluto):", ciclos)
    print("negativos con algún resto que resiste hasta %d (x, su ciclo, restos):" % A_MAX, con_eternas)
    print("el -25 y el -37 están en el ciclo del -17 (T(-17) = -25, T(-25) = -37):",
          c.T(-17) == -25 and c.T(-25) == -37)
