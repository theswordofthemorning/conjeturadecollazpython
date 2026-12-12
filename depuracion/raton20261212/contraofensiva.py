# Fase 2 «Ratón con Collatz» · 12-12-2026 · contraofensiva contra los rebeldes.
#
# Rebeldes: los N que dejan resto 3 o 7 al dividir por 12 (los únicos sin gemelo
# menor explícito en IgualdadIdentitaria.lean). Este programa busca reglas que
# conquisten familias enteras: para una clase N = r + M t (M = 2^a 3^b, t >= 0),
# un número m = alfa t + beta, menor que N para todo t, cuyo camino se junta con
# el de N. Una regla vale para infinitos números a la vez, no se comprueba uno a uno.
#
# Mapa: atajo T(n) = n/2 si n es par y (3n+1)/2 si n es impar («preguntas»).
# Para j <= a, T^j(r + M t) = B_j + A_j t con A_j = 3^u M / 2^j (u = impares vistos).
# Armas:
#   bajada:  el propio punto B_j + A_j t ya es menor que N;
#   cadena:  desde el punto se camina hacia atrás con «doble» (x -> 2x) y
#            «impar» (x -> (2x-1)/3, si x deja resto 2 al dividir por 3), hasta
#            un m menor que N. El primer movimiento sale del camino de N.
# Si la regla vale desde cierto t0, los miembros con t < t0 se comprueban uno a uno.
#
# Uso: python -B -X utf8 contraofensiva.py [PROFUNDIDAD] [POTENCIA_TRES] [MAX_DOBLES]

import sys

PROFUNDIDAD = 20       # cifras binarias que mira la regla (a máxima)
POTENCIA_TRES = 1      # el módulo inicial es 4 * 3^POTENCIA_TRES
MAX_DOBLES = 3         # movimientos «doble» permitidos en cada cadena
SOLO_BAJADA = False    # True: solo el arma «bajada», para comparar


def T(n):
    if n % 2 == 0:
        return n // 2
    return (3 * n + 1) // 2


def cuantos_tres(x):
    cuenta = 0
    while x % 3 == 0:
        x = x // 3
        cuenta = cuenta + 1
    return cuenta


def desde_cuando(alfa, beta, M, r):
    # Primer t desde el que alfa t + beta < M t + r para siempre; None si nunca.
    if alfa > M:
        return None
    if beta < r:
        return 0
    if alfa == M:
        return None
    return (beta - r) // (M - alfa) + 1


def buscar_cadena(alfa, beta, M, r, dobles, exigido):
    # Devuelve (t0, movimientos) de la mejor cadena encontrada, o (None, "").
    mejor = (None, "")
    opciones = []
    if exigido != "D" and alfa % 3 == 0 and beta % 3 == 2:
        opciones.append(("I", 2 * alfa // 3, (2 * beta - 1) // 3, dobles))
    if exigido != "I" and dobles > 0:
        opciones.append(("D", 2 * alfa, 2 * beta, dobles - 1))
    for letra, a2, b2, d2 in opciones:
        t0 = desde_cuando(a2, b2, M, r)
        if t0 == 0:
            return (0, letra)
        if t0 is not None and (mejor[0] is None or t0 < mejor[0]):
            mejor = (t0, letra)
        # poda: aun usando todos los tres que quedan, ¿se puede bajar de M?
        k = cuantos_tres(a2)
        if a2 * 2 ** k > M * 3 ** k:
            continue
        if beta % 3 == 0 and alfa % 3 == 0 and letra == "D":
            continue
        t1, resto = buscar_cadena(a2, b2, M, r, d2, None)
        if t1 == 0:
            return (0, letra + resto)
        if t1 is not None and (mejor[0] is None or t1 < mejor[0]):
            mejor = (t1, letra + resto)
    return mejor


def examinar(M, a, r):
    # Recorre los puntos y_j = B_j + A_j t (j = 0..a) y busca un arma que gane.
    A = M
    B = r
    paso_anterior = None
    mejor = None
    for j in range(0, a + 1):
        if j >= 1:
            t0 = desde_cuando(A, B, M, r)
            if t0 is not None and (mejor is None or t0 < mejor[0]):
                mejor = (t0, j, "bajada", A, B)
                if t0 == 0:
                    return mejor
        if not SOLO_BAJADA:
            if j == 0:
                exigido = None
            elif paso_anterior == 0:
                exigido = "I"
            else:
                exigido = "D"
            t0, mov = buscar_cadena(A, B, M, r, MAX_DOBLES, exigido)
            if t0 is not None and (mejor is None or t0 < mejor[0]):
                mejor = (t0, j, mov, A, B)
                if t0 == 0:
                    return mejor
        if j < a:
            if B % 2 == 0:
                paso_anterior = 0
                A = A // 2
                B = B // 2
            else:
                paso_anterior = 1
                A = 3 * A // 2
                B = (3 * B + 1) // 2
    return mejor


def tiene_gemelo_menor(N, tope=100000):
    # Comprobación directa para miembros sueltos: ¿su camino baja de N?
    v = N
    for i in range(tope):
        v = T(v)
        if v < N:
            return True
    return False


def campana(profundidad, potencia_tres):
    M0 = 4 * 3 ** potencia_tres
    abiertas = [r for r in range(1, M0 + 1) if r % 12 in (3, 7)]
    M = M0
    densidad_rebelde = 2 / 12
    print("Módulo inicial", M0, "| clases rebeldes:", len(abiertas),
          "| armas:", "solo bajada" if SOLO_BAJADA else "bajada y cadenas, dobles <= " + str(MAX_DOBLES))
    conquistadas = 0
    excepciones = []
    por_arma = {}
    ejemplos = []
    for a in range(2, profundidad + 1):
        siguen = []
        en_este_nivel = {}
        for r in abiertas:
            res = examinar(M, a, r)
            if res is None:
                siguen.append(r)
                continue
            t0, j, arma, A, B = res
            conquistadas = conquistadas + 1
            clave = "bajada" if arma == "bajada" else ("antepasado" if j == 0 else "visita")
            por_arma[clave] = por_arma.get(clave, 0) + 1
            en_este_nivel[clave] = en_este_nivel.get(clave, 0) + 1
            for t in range(t0):
                N = r + M * t
                excepciones.append(N)
            if len(ejemplos) < 12:
                ejemplos.append((M, r, j, arma, t0))
        densidad = len(siguen) / M
        print("  a =", a, "| módulo", M, "| clases abiertas:", len(siguen),
              "| rebeldes que quedan:", round(100 * densidad / densidad_rebelde, 3), "% de los rebeldes",
              "(" + str(round(100 * densidad, 4)) + " % de todos los enteros)",
              "| conquistas del nivel:", en_este_nivel)
        if a < profundidad:
            abiertas = []
            for r in siguen:
                abiertas.append(r)
                abiertas.append(r + M)
            M = 2 * M
        else:
            abiertas = siguen
    print("Clases conquistadas por arma:", por_arma)
    malas = [N for N in excepciones if not tiene_gemelo_menor(N)]
    print("Miembros sueltos comprobados uno a uno:", len(excepciones), "| sin gemelo:", malas)
    print("Primeras reglas (módulo, resto, punto j, arma o cadena, t0):")
    for e in ejemplos:
        print("  ", e)
    print("Rebeldes que siguen abiertos (los 20 menores):", sorted(abiertas)[:20])
    return abiertas, M


if __name__ == "__main__":
    if len(sys.argv) > 1:
        PROFUNDIDAD = int(sys.argv[1])
    if len(sys.argv) > 2:
        POTENCIA_TRES = int(sys.argv[2])
    if len(sys.argv) > 3:
        MAX_DOBLES = int(sys.argv[3])
    if len(sys.argv) > 4 and sys.argv[4] == "bajada":
        SOLO_BAJADA = True
    campana(PROFUNDIDAD, POTENCIA_TRES)
