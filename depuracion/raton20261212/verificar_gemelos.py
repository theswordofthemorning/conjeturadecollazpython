# Fase 2 «Ratón con Collatz» · 12-12-2026
# Control independiente, en Python, de los números que se anotan en
# FASE_2_RATON_CON_COLLATZ.md (sección «Igualdad identitaria»).
#
# Se ejecuta con:  python -B -X utf8 verificar_gemelos.py
# Para cambiar el alcance, editar los valores de aquí abajo.

LIMITE = 1000000          # revisa los gemelos menores de 2 hasta LIMITE
EXPONENTES = [10, 20]     # cuenta los que no caen antes de leerse, hasta 2^e
CIFRAS_TERRAS = 10        # comprueba el primer piso para k = 1 .. CIFRAS_TERRAS


# Mapa clásico: un paso es n/2 si n es par y 3n+1 si n es impar.
def paso(n):
    if n % 2 == 0:
        return n // 2
    return 3 * n + 1


# Atajo: n/2 si n es par y (3n+1)/2 si n es impar. Cada paso es una «pregunta».
def atajo(n):
    if n % 2 == 0:
        return n // 2
    return (3 * n + 1) // 2


# Dónde está n después de k pasos clásicos.
def camino(k, n):
    for i in range(k):
        n = paso(n)
    return n


# Cuántos pasos clásicos tarda n en llegar a 1.
def pasos_hasta_1(n):
    pasos = 0
    while n != 1:
        n = paso(n)
        pasos = pasos + 1
    return pasos


# Cuántas preguntas (pasos del atajo) tarda n en quedar por debajo de sí mismo.
def preguntas_para_bajar(n):
    valor = n
    preguntas = 0
    while valor >= n:
        valor = atajo(valor)
        preguntas = preguntas + 1
    return preguntas


# Las primeras k respuestas de n: «I» si es impar, «P» si es par.
def respuestas(n, k):
    texto = ""
    for i in range(k):
        if n % 2 == 0:
            texto = texto + "P"
        else:
            texto = texto + "I"
        n = atajo(n)
    return texto


def ejemplo_27_y_221():
    print("El 27 está en el", camino(77, 27), "después de 77 pasos.")
    print("El 221 está en el", camino(80, 221), "después de 80 pasos.")
    print("Pasos hasta 1: el 27 tarda", pasos_hasta_1(27), "y el 221 tarda", pasos_hasta_1(221))
    for j in range(0, 40):
        assert camino(77 + j, 27) == camino(80 + j, 221)
    print("Desde el 9232 van juntos (comprobado 40 pasos).")


def gemelos_menores():
    con_gemelo = 0
    pendientes = 0
    for N in range(2, LIMITE + 1):
        if N % 12 == 3 or N % 12 == 7:
            pendientes = pendientes + 1
            continue
        if N % 2 == 0:
            # par: en un paso llega a N/2
            gemelo = N // 2
            assert camino(1, N) == gemelo
        elif N % 4 == 1:
            # N = 4q+1: en tres pasos llega a 3q+1
            gemelo = 3 * (N // 4) + 1
            assert camino(3, N) == gemelo
        else:
            # lo que queda deja resto 2 al dividir por 3:
            # el camino del impar (2N-1)/3 pasa por N en dos pasos
            assert N % 3 == 2
            gemelo = (2 * N - 1) // 3
            assert camino(2, gemelo) == N
        assert 1 <= gemelo < N
        con_gemelo = con_gemelo + 1
    print("Del 2 al", LIMITE, ":", con_gemelo, "con gemelo menor explícito y",
          pendientes, "pendientes (resto 3 o 7 al dividir por 12).")


def primer_piso():
    print("El 7 necesita", preguntas_para_bajar(7), "preguntas para caer; el 27 necesita",
          preguntas_para_bajar(27))
    # mismas k cifras binarias finales <-> mismas k primeras respuestas
    for k in range(1, CIFRAS_TERRAS + 1):
        vistas = {}
        for r in range(1, 2 ** k + 1):
            texto = respuestas(r, k)
            assert texto not in vistas
            vistas[texto] = r
        for n in range(1, 5000):
            r = n % (2 ** k)
            if r == 0:
                r = 2 ** k
            assert respuestas(n, k) == respuestas(r, k)
    print("Primer piso comprobado para k = 1 ..", CIFRAS_TERRAS)
    for e in EXPONENTES:
        tope = 2 ** e
        cuenta = 0
        for n in range(2, tope + 1):
            # no cae antes de que se lean todas sus cifras binarias
            if preguntas_para_bajar(n) >= n.bit_length():
                cuenta = cuenta + 1
        porcentaje = round(100 * cuenta / (tope - 1), 1)
        print("Del 2 al 2^" + str(e) + ":", cuenta, "de", tope - 1,
              "no caen antes de leerse (" + str(porcentaje) + " %).")


if __name__ == "__main__":
    ejemplo_27_y_221()
    gemelos_menores()
    primer_piso()
